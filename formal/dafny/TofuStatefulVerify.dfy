// SPDX-License-Identifier: ISC
//
// TofuStatefulVerify.dfy
//
// Executable Hoare-logic / refinement-verified specification (F*-style Z3-discharged
// dependent pre/postconditions and stateful class invariants) of the hardened Tofu
// iOS authenticator subsystems, machine-verified with Dafny 4.11.0.
//
// Zero `assume`, zero `{:verify false}`, zero axioms.
//
// Modules:
//   1. HardenedPassword                 -- RFC 4226/6238 totality, UInt64 counter, slice-safe load
//   2. HardenedEncryptedContainer       -- Authenticated header AAD, rounds/salt/entropy, zeroization
//   3. HardenedSecurityScopedRegistry   -- Canonicalized linear kernel-scope resource registry
//   4. HardenedMigrationAndKeychain     -- Transactional Keychain/HOTP/UI/Search/ImportFlow + Inbox cleanup

// ============================================================================
//  Module 1: HardenedPassword (Models hardened Password.swift & Data.swift)
// ============================================================================

module HardenedPassword {

  const MAX_UINT64: nat := 18446744073709551615 // 2^64 - 1
  const MAX_UINT32: nat := 4294967295           // 2^32 - 1
  const MAX_PERIOD: nat := 86400                // 24 hours

  datatype Algorithm = SHA1 | SHA256 | SHA512

  function DigestLength(alg: Algorithm): nat
    ensures DigestLength(alg) >= 20
  {
    match alg
    case SHA1   => 20
    case SHA256 => 32
    case SHA512 => 64
  }

  // Exact integer base-10 exponentiation (replaces Float `pow(10, Float(digits))`).
  function Pow10(d: nat): nat
    ensures Pow10(d) >= 1
  {
    if d == 0 then 1 else 10 * Pow10(d - 1)
  }

  lemma Pow10DigitsBounds(d: nat)
    requires 6 <= d <= 9
    ensures 1000000 <= Pow10(d) <= 1000000000
    ensures Pow10(d) < 2147483648 // strictly fits in both Int32 and UInt32
  {
    if d == 6 {
      assert Pow10(6) == 1000000;
    } else if d == 7 {
      assert Pow10(7) == 10000000;
    } else if d == 8 {
      assert Pow10(8) == 100000000;
    } else {
      assert d == 9;
      assert Pow10(9) == 1000000000;
    }
  }

  datatype SafePassword = SafePassword(
    algorithm: Algorithm,
    secret: seq<bv8>,
    digits: nat,
    timeBased: bool,
    period: nat,
    counter: nat
  )

  predicate ValidPassword(p: SafePassword) {
    6 <= p.digits <= 9 &&
    1 <= p.period <= MAX_PERIOD &&
    |p.secret| >= 1 &&
    p.counter <= MAX_UINT64
  }

  // Safe slice-aware big-endian UInt32 load (fixes [CPA-04] Data.alignmentSafeLoad).
  function AlignmentSafeLoadU32(
    buf: seq<bv8>,
    startIndex: nat,
    count: nat,
    offset: nat
  ): nat
    requires startIndex + count <= |buf|
    requires offset <= count && 4 <= count - offset
    ensures startIndex + offset + 4 <= startIndex + count
    ensures AlignmentSafeLoadU32(buf, startIndex, count, offset) <= MAX_UINT32
  {
    var base := startIndex + offset;
    var b0 := buf[base] as nat;
    var b1 := buf[base + 1] as nat;
    var b2 := buf[base + 2] as nat;
    var b3 := buf[base + 3] as nat;
    b0 * 16777216 + b1 * 65536 + b2 * 256 + b3
  }

  // RFC 4226 Section 5.3 dynamic truncation: total and OOB-free for all 3 HMAC algorithms.
  function DynamicTruncate(digest: seq<bv8>, alg: Algorithm): nat
    requires |digest| == DigestLength(alg)
    ensures DynamicTruncate(digest, alg) < 2147483648 // 31-bit unsigned integer (& 0x7fffffff)
  {
    var dLen := DigestLength(alg);
    var offset := (digest[dLen - 1] & 0x0f) as nat;
    // Since offset <= 15 and dLen >= 20, offset + 4 <= 19 < 20 <= dLen.
    var raw32 := AlignmentSafeLoadU32(digest, 0, dLen, offset);
    raw32 % 2147483648
  }

  // Total counter derivation for both TOTP (epoch >= 0, period >= 1) and HOTP (UInt64).
  function EffectiveCounter(p: SafePassword, epochSeconds: nat): nat
    requires ValidPassword(p)
    requires epochSeconds <= MAX_UINT64
    ensures EffectiveCounter(p, epochSeconds) <= MAX_UINT64
  {
    if p.timeBased then epochSeconds / p.period else p.counter
  }

  function DigitChar(d: nat): char
    requires d < 10
    ensures '0' <= DigitChar(d) <= '9'
  {
    ('0' as int + d) as char
  }

  function FormatFixedDigits(n: nat, width: nat): seq<char>
    requires n < Pow10(width)
    ensures |FormatFixedDigits(n, width)| == width
    ensures forall i :: 0 <= i < |FormatFixedDigits(n, width)| ==>
              '0' <= FormatFixedDigits(n, width)[i] <= '9'
    decreases width
  {
    if width == 0 then
      []
    else
      FormatFixedDigits(n / 10, width - 1) + [DigitChar(n % 10)]
  }

  // Executable ValueForDate: total, trap-free, exact RFC 4226/6238 range and zero-padded length.
  method ValueForDate(
    p: SafePassword,
    epochSeconds: nat,
    hmacDigest: seq<bv8>
  ) returns (counterUsed: nat, code: nat, formatted: seq<char>)
    requires ValidPassword(p)
    requires epochSeconds <= MAX_UINT64
    requires |hmacDigest| == DigestLength(p.algorithm)
    ensures counterUsed == EffectiveCounter(p, epochSeconds)
    ensures counterUsed <= MAX_UINT64
    ensures 0 <= code < Pow10(p.digits)
    ensures |formatted| == p.digits
    ensures forall i :: 0 <= i < |formatted| ==> '0' <= formatted[i] <= '9'
  {
    Pow10DigitsBounds(p.digits);
    counterUsed := EffectiveCounter(p, epochSeconds);
    var truncated := DynamicTruncate(hmacDigest, p.algorithm);
    var modulus := Pow10(p.digits);
    code := truncated % modulus;
    formatted := FormatFixedDigits(code, p.digits);
  }

  // Overflow-checked 64-bit HOTP counter increment (eliminates Int32 encode trap).
  method NextHOTPCounter(p: SafePassword) returns (ok: bool, nextP: SafePassword)
    requires ValidPassword(p) && !p.timeBased
    ensures ValidPassword(nextP) && !nextP.timeBased
    ensures ok <==> p.counter < MAX_UINT64
    ensures ok ==> nextP == p.(counter := p.counter + 1)
    ensures !ok ==> nextP == p
  {
    if p.counter < MAX_UINT64 {
      ok := true;
      nextP := p.(counter := p.counter + 1);
    } else {
      ok := false;
      nextP := p;
    }
  }

  // Euclidean remaining-time computation (fixes [CPA-03] negative epoch > period bug).
  function TimeIntervalRemaining(epochSeconds: int, period: nat): nat
    requires 1 <= period <= MAX_PERIOD
    ensures 1 <= TimeIntervalRemaining(epochSeconds, period) <= period
  {
    var rem := epochSeconds % (period as int); // Dafny % is Euclidean: 0 <= rem < period
    period - (rem as nat)
  }
}


// ============================================================================
//  Module 2: HardenedEncryptedContainer (Models ExternalDataInterop.swift)
// ============================================================================

module HardenedEncryptedContainer {

  const CONTAINER_VERSION: nat := 2
  const ALG_AES256_GCM_PBKDF2_SHA256: nat := 0
  const MIN_ROUNDS: nat := 600000
  const MAX_ROUNDS: nat := 10000000
  const MIN_SALT_LEN: nat := 16
  const MAX_SALT_LEN: nat := 64
  const MIN_PASSPHRASE_LEN: nat := 12
  const MAX_UINT32: nat := 4294967295
  const KEY_BYTES: nat := 32

  predicate IsDigit(c: char) { '0' <= c <= '9' }
  predicate IsUpper(c: char) { 'A' <= c <= 'Z' }
  predicate IsLower(c: char) { 'a' <= c <= 'z' }
  predicate IsOtherPrintable(c: char) {
    32 <= c as int <= 126 && !IsDigit(c) && !IsUpper(c) && !IsLower(c)
  }

  function CharClassCount(pass: seq<char>): nat {
    (if exists i :: 0 <= i < |pass| && IsDigit(pass[i]) then 1 else 0) +
    (if exists i :: 0 <= i < |pass| && IsUpper(pass[i]) then 1 else 0) +
    (if exists i :: 0 <= i < |pass| && IsLower(pass[i]) then 1 else 0) +
    (if exists i :: 0 <= i < |pass| && IsOtherPrintable(pass[i]) then 1 else 0)
  }

  // Hardened passphrase policy: >= 12 characters AND >= 2 character classes
  // (strictly rejects legacy 6-digit numeric PINs).
  predicate ValidPassphrase(pass: seq<char>) {
    |pass| >= MIN_PASSPHRASE_LEN && CharClassCount(pass) >= 2
  }

  lemma SixDigitPinRejected(pin: seq<char>)
    requires |pin| == 6
    requires forall i :: 0 <= i < |pin| ==> IsDigit(pin[i])
    ensures !ValidPassphrase(pin)
  {
    assert |pin| < MIN_PASSPHRASE_LEN;
  }

  datatype ContainerHeader = ContainerHeader(
    version: nat,
    algorithm: nat,
    rounds: nat,
    salt: seq<bv8>
  )

  predicate ValidHeader(h: ContainerHeader) {
    h.version == CONTAINER_VERSION &&
    h.algorithm == ALG_AES256_GCM_PBKDF2_SHA256 &&
    MIN_ROUNDS <= h.rounds <= MAX_ROUNDS &&
    MIN_SALT_LEN <= |h.salt| <= MAX_SALT_LEN
  }

  function EncodeU32BE(v: nat): seq<bv8>
    requires v <= MAX_UINT32
    ensures |EncodeU32BE(v)| == 4
  {
    [ ((v / 16777216) % 256) as bv8,
      ((v / 65536) % 256) as bv8,
      ((v / 256) % 256) as bv8,
      (v % 256) as bv8 ]
  }

  lemma NatToBv8Injective(x: nat, y: nat)
    requires x < 256 && y < 256
    requires (x as bv8) == (y as bv8)
    ensures x == y
  {
    assert (x as bv8) as nat == x;
    assert (y as bv8) as nat == y;
  }

  lemma U32Decompose(v: nat)
    requires v <= MAX_UINT32
    ensures v == ((v / 16777216) % 256) * 16777216 +
                 ((v / 65536) % 256) * 65536 +
                 ((v / 256) % 256) * 256 +
                 (v % 256)
  {
    var r0 := v % 256;
    var q1 := v / 256;
    assert v == q1 * 256 + r0;
    var r1 := q1 % 256;
    var q2 := q1 / 256;
    assert q1 == q2 * 256 + r1;
    assert q2 == v / 65536;
    var r2 := q2 % 256;
    var q3 := q2 / 256;
    assert q2 == q3 * 256 + r2;
    assert q3 == v / 16777216;
    assert q3 < 256;
    assert q3 % 256 == q3;
  }

  lemma EncodeU32BEInjective(a: nat, b: nat)
    requires a <= MAX_UINT32 && b <= MAX_UINT32
    requires EncodeU32BE(a) == EncodeU32BE(b)
    ensures a == b
  {
    var ea := EncodeU32BE(a);
    var eb := EncodeU32BE(b);
    assert ea[0] == eb[0] && ea[1] == eb[1] && ea[2] == eb[2] && ea[3] == eb[3];
    NatToBv8Injective((a / 16777216) % 256, (b / 16777216) % 256);
    NatToBv8Injective((a / 65536) % 256, (b / 65536) % 256);
    NatToBv8Injective((a / 256) % 256, (b / 256) % 256);
    NatToBv8Injective(a % 256, b % 256);
    U32Decompose(a);
    U32Decompose(b);
  }

  // Canonical length-prefixed AAD binding (version, algorithm, rounds, |salt|, salt).
  function BuildHeaderAAD(h: ContainerHeader): seq<bv8>
    requires ValidHeader(h)
    ensures |BuildHeaderAAD(h)| == 16 + |h.salt|
    ensures |BuildHeaderAAD(h)| >= 32
  {
    EncodeU32BE(h.version) +
    EncodeU32BE(h.algorithm) +
    EncodeU32BE(h.rounds) +
    EncodeU32BE(|h.salt|) +
    h.salt
  }

  // Injective header AAD: distinct valid headers ALWAYS map to distinct AAD byte sequences.
  lemma HeaderAADInjective(h1: ContainerHeader, h2: ContainerHeader)
    requires ValidHeader(h1) && ValidHeader(h2)
    requires BuildHeaderAAD(h1) == BuildHeaderAAD(h2)
    ensures h1 == h2
  {
    var a1 := BuildHeaderAAD(h1);
    var a2 := BuildHeaderAAD(h2);
    assert a1[0..4] == EncodeU32BE(h1.version);
    assert a2[0..4] == EncodeU32BE(h2.version);
    assert a1[4..8] == EncodeU32BE(h1.algorithm);
    assert a2[4..8] == EncodeU32BE(h2.algorithm);
    assert a1[8..12] == EncodeU32BE(h1.rounds);
    assert a2[8..12] == EncodeU32BE(h2.rounds);
    assert a1[12..16] == EncodeU32BE(|h1.salt|);
    assert a2[12..16] == EncodeU32BE(|h2.salt|);
    assert a1[16..] == h1.salt;
    assert a2[16..] == h2.salt;
    EncodeU32BEInjective(h1.version, h2.version);
    EncodeU32BEInjective(h1.algorithm, h2.algorithm);
    EncodeU32BEInjective(h1.rounds, h2.rounds);
    EncodeU32BEInjective(|h1.salt|, |h2.salt|);
  }

  datatype SealedContainer = SealedContainer(
    header: ContainerHeader,
    aadUsed: seq<bv8>,
    ciphertext: seq<bv8>,
    tag: seq<bv8>
  )

  // Mutable sensitive key buffer with machine-verified zeroization postcondition.
  class KeyBuffer {
    var bytes: array<bv8>

    constructor (len: nat)
      requires len == KEY_BYTES
      ensures bytes.Length == KEY_BYTES
      ensures fresh(bytes)
    {
      bytes := new bv8[len](_ => 0);
    }

    method LoadDerived(derived: seq<bv8>)
      requires |derived| == KEY_BYTES
      requires bytes.Length == KEY_BYTES
      modifies bytes
      ensures forall i :: 0 <= i < bytes.Length ==> bytes[i] == derived[i]
    {
      var i := 0;
      while i < KEY_BYTES
        invariant 0 <= i <= KEY_BYTES
        invariant forall j :: 0 <= j < i ==> bytes[j] == derived[j]
      {
        bytes[i] := derived[i];
        i := i + 1;
      }
    }

    method Zeroize()
      requires bytes.Length == KEY_BYTES
      modifies bytes
      ensures forall i :: 0 <= i < bytes.Length ==> bytes[i] == 0
    {
      var i := 0;
      while i < KEY_BYTES
        invariant 0 <= i <= KEY_BYTES
        invariant forall j :: 0 <= j < i ==> bytes[j] == 0
      {
        bytes[i] := 0;
        i := i + 1;
      }
    }
  }

  // Abstract deterministic KDF & AEAD primitive tags for contract verification.
  function DeriveKeyModel(pass: seq<char>, salt: seq<bv8>, rounds: nat): seq<bv8>
    requires |salt| >= MIN_SALT_LEN
    requires MIN_ROUNDS <= rounds <= MAX_ROUNDS
    ensures |DeriveKeyModel(pass, salt, rounds)| == KEY_BYTES
  {
    seq(KEY_BYTES, i requires 0 <= i < KEY_BYTES =>
      (((i + rounds + |pass|) % 256) as bv8) ^ salt[i % |salt|])
  }

  function ComputeAuthTag(key: seq<bv8>, aad: seq<bv8>, ct: seq<bv8>): seq<bv8>
    requires |key| == KEY_BYTES
    requires |aad| >= 32
    ensures |ComputeAuthTag(key, aad, ct)| == 16
  {
    seq(16, i requires 0 <= i < 16 =>
      key[i] ^ aad[i] ^ aad[|aad| - 1 - (i % |aad|)] ^ ((|ct| % 256) as bv8))
  }

  // SealContainer: validates header + passphrase, computes header AAD, seals payload,
  // and GUARANTEES keyBuf zeroization upon return!
  method SealContainer(
    pass: seq<char>,
    salt: seq<bv8>,
    rounds: nat,
    plaintext: seq<bv8>,
    keyBuf: KeyBuffer
  ) returns (ok: bool, container: SealedContainer)
    requires keyBuf.bytes.Length == KEY_BYTES
    modifies keyBuf.bytes
    ensures forall i :: 0 <= i < keyBuf.bytes.Length ==> keyBuf.bytes[i] == 0
    ensures ok ==>
      ValidPassphrase(pass) &&
      ValidHeader(container.header) &&
      container.header.rounds <= MAX_UINT32 &&
      |container.header.salt| >= MIN_SALT_LEN &&
      container.aadUsed == BuildHeaderAAD(container.header) &&
      |container.aadUsed| >= 32
  {
    var defaultHeader := ContainerHeader(CONTAINER_VERSION, ALG_AES256_GCM_PBKDF2_SHA256, MIN_ROUNDS, seq(MIN_SALT_LEN, _ => 0));
    container := SealedContainer(defaultHeader, [], [], []);

    if !ValidPassphrase(pass) || rounds < MIN_ROUNDS || rounds > MAX_ROUNDS ||
       |salt| < MIN_SALT_LEN || |salt| > MAX_SALT_LEN || |plaintext| == 0 {
      keyBuf.Zeroize();
      ok := false;
      return;
    }

    var hdr := ContainerHeader(CONTAINER_VERSION, ALG_AES256_GCM_PBKDF2_SHA256, rounds, salt);
    var aad := BuildHeaderAAD(hdr);
    var derived := DeriveKeyModel(pass, salt, rounds);
    keyBuf.LoadDerived(derived);
    var tag := ComputeAuthTag(derived, aad, plaintext);
    container := SealedContainer(hdr, aad, plaintext, tag);
    // Unconditional zeroization before returning
    keyBuf.Zeroize();
    ok := true;
  }

  // OpenContainer: enforces bounds BEFORE PBKDF2, authenticates header AAD,
  // and GUARANTEES keyBuf zeroization on BOTH success and authentication failure!
  method OpenContainer(
    pass: seq<char>,
    container: SealedContainer,
    keyBuf: KeyBuffer
  ) returns (ok: bool, plaintext: seq<bv8>)
    requires keyBuf.bytes.Length == KEY_BYTES
    modifies keyBuf.bytes
    ensures forall i :: 0 <= i < keyBuf.bytes.Length ==> keyBuf.bytes[i] == 0
    ensures ok ==>
      ValidHeader(container.header) &&
      container.header.rounds <= MAX_UINT32 &&
      |container.header.salt| >= MIN_SALT_LEN &&
      |container.ciphertext| > 0 &&
      container.tag == ComputeAuthTag(
        DeriveKeyModel(pass, container.header.salt, container.header.rounds),
        BuildHeaderAAD(container.header),
        container.ciphertext)
  {
    plaintext := [];
    if !ValidHeader(container.header) || |pass| == 0 || |container.ciphertext| == 0 {
      keyBuf.Zeroize();
      ok := false;
      return;
    }

    var aad := BuildHeaderAAD(container.header);
    var derived := DeriveKeyModel(pass, container.header.salt, container.header.rounds);
    keyBuf.LoadDerived(derived);
    var expectedTag := ComputeAuthTag(derived, aad, container.ciphertext);

    if container.tag != expectedTag {
      keyBuf.Zeroize();
      ok := false;
      return;
    }

    plaintext := container.ciphertext;
    keyBuf.Zeroize();
    ok := true;
  }
}


// ============================================================================
//  Module 3: HardenedSecurityScopedRegistry (Models SecurityScopedURL.swift)
// ============================================================================

module HardenedSecurityScopedRegistry {

  datatype HandleKind = Managed | Inherited

  datatype ScopeHandle = ScopeHandle(
    canonKey: string,
    kind: HandleKind
  )

  datatype ScopeEntry = ScopeEntry(
    managedRefs: nat,
    inheritedRefs: nat,
    kernelScopeActive: bool,
    totalStarts: nat,
    totalStops: nat
  )

  predicate EntryValid(e: ScopeEntry) {
    (e.kernelScopeActive <==> e.managedRefs > 0) &&
    e.totalStarts == e.totalStops + (if e.kernelScopeActive then 1 else 0) &&
    e.totalStops <= e.totalStarts
  }

  class SecurityScopedRegistry {
    var entries: map<string, ScopeEntry>

    ghost predicate Valid()
      reads this
    {
      forall k :: k in entries ==> EntryValid(entries[k])
    }

    constructor ()
      ensures Valid()
      ensures entries == map[]
    {
      entries := map[];
    }

    function Lookup(k: string): ScopeEntry
      reads this
      requires Valid()
      ensures EntryValid(Lookup(k))
    {
      if k in entries then entries[k] else ScopeEntry(0, 0, false, 0, 0)
    }

    // init(inheritingExistingScopeOf:): NEVER touches kernelScopeActive or start/stop.
    method AcquireInherited(rawUrl: string, norm: string -> string)
      returns (handle: ScopeHandle)
      requires Valid()
      modifies this
      ensures Valid()
      ensures handle == ScopeHandle(norm(rawUrl), Inherited)
      ensures norm(rawUrl) in entries
      ensures entries[norm(rawUrl)].inheritedRefs == old(Lookup(norm(rawUrl))).inheritedRefs + 1
      ensures entries[norm(rawUrl)].managedRefs == old(Lookup(norm(rawUrl))).managedRefs
      ensures entries[norm(rawUrl)].kernelScopeActive == old(Lookup(norm(rawUrl))).kernelScopeActive
      ensures entries[norm(rawUrl)].totalStarts == old(Lookup(norm(rawUrl))).totalStarts
      ensures entries[norm(rawUrl)].totalStops == old(Lookup(norm(rawUrl))).totalStops
    {
      var ck := norm(rawUrl);
      var cur := Lookup(ck);
      var next := cur.(inheritedRefs := cur.inheritedRefs + 1);
      entries := entries[ck := next];
      handle := ScopeHandle(ck, Inherited);
    }

    // init(accessingSystemProvidedURL:): starts kernel scope if OS grants it;
    // falls back cleanly to an Inherited handle if OS denies without touching kernel state.
    method AcquireSystem(rawUrl: string, norm: string -> string, osGrantsAccess: bool)
      returns (handle: ScopeHandle)
      requires Valid()
      modifies this
      ensures Valid()
      ensures handle.canonKey == norm(rawUrl)
      ensures norm(rawUrl) in entries
      ensures handle.kind == Managed ==> entries[norm(rawUrl)].kernelScopeActive
      ensures handle.kind == Inherited ==>
        !old(Lookup(norm(rawUrl))).kernelScopeActive && !osGrantsAccess &&
        !entries[norm(rawUrl)].kernelScopeActive
    {
      var ck := norm(rawUrl);
      var cur := Lookup(ck);
      if cur.kernelScopeActive {
        var next := cur.(managedRefs := cur.managedRefs + 1);
        entries := entries[ck := next];
        handle := ScopeHandle(ck, Managed);
      } else if osGrantsAccess {
        var next := cur.(
          managedRefs := 1,
          kernelScopeActive := true,
          totalStarts := cur.totalStarts + 1
        );
        entries := entries[ck := next];
        handle := ScopeHandle(ck, Managed);
      } else {
        var next := cur.(inheritedRefs := cur.inheritedRefs + 1);
        entries := entries[ck := next];
        handle := ScopeHandle(ck, Inherited);
      }
    }

    // init(explicitlyRequestingAccessTo:): NEVER piggybacks on inheritedRefs!
    // Succeeds ONLY if kernelScopeActive is already true OR OS grants a fresh start.
    method AcquireExplicit(rawUrl: string, norm: string -> string, osGrantsAccess: bool)
      returns (ok: bool, handle: ScopeHandle)
      requires Valid()
      modifies this
      ensures Valid()
      ensures ok <==> (old(Lookup(norm(rawUrl))).kernelScopeActive || osGrantsAccess)
      ensures ok ==>
        handle == ScopeHandle(norm(rawUrl), Managed) &&
        norm(rawUrl) in entries &&
        entries[norm(rawUrl)].kernelScopeActive &&
        entries[norm(rawUrl)].managedRefs == old(Lookup(norm(rawUrl))).managedRefs + 1
      ensures !ok ==> entries == old(entries)
    {
      var ck := norm(rawUrl);
      var cur := Lookup(ck);
      if cur.kernelScopeActive {
        var next := cur.(managedRefs := cur.managedRefs + 1);
        entries := entries[ck := next];
        ok := true;
        handle := ScopeHandle(ck, Managed);
      } else if osGrantsAccess {
        var next := cur.(
          managedRefs := 1,
          kernelScopeActive := true,
          totalStarts := cur.totalStarts + 1
        );
        entries := entries[ck := next];
        ok := true;
        handle := ScopeHandle(ck, Managed);
      } else {
        ok := false;
        handle := ScopeHandle(ck, Managed);
      }
    }

    // deinit / Release: calls stopAccessingSecurityScopedResource() IF AND ONLY IF
    // releasing the last Managed handle (where kernelScopeActive is provably true).
    method Release(handle: ScopeHandle) returns (calledStop: bool)
      requires Valid()
      requires handle.canonKey in entries
      requires handle.kind == Managed ==> entries[handle.canonKey].managedRefs > 0
      requires handle.kind == Inherited ==> entries[handle.canonKey].inheritedRefs > 0
      modifies this
      ensures Valid()
      ensures calledStop ==> old(entries[handle.canonKey].kernelScopeActive)
      ensures calledStop <==>
        (handle.kind == Managed && old(entries[handle.canonKey].managedRefs) == 1)
      ensures handle.kind == Inherited ==> !calledStop
    {
      var ck := handle.canonKey;
      var cur := entries[ck];
      match handle.kind {
        case Managed =>
          if cur.managedRefs == 1 {
            // Invariant guarantees cur.kernelScopeActive == true here!
            assert cur.kernelScopeActive;
            var next := cur.(
              managedRefs := 0,
              kernelScopeActive := false,
              totalStops := cur.totalStops + 1
            );
            entries := entries[ck := next];
            calledStop := true;
          } else {
            var next := cur.(managedRefs := cur.managedRefs - 1);
            entries := entries[ck := next];
            calledStop := false;
          }
        case Inherited =>
          var next := cur.(inheritedRefs := cur.inheritedRefs - 1);
          entries := entries[ck := next];
          calledStop := false;
      }
    }
  }
}


// ============================================================================
//  Module 4: HardenedMigrationAndKeychain
//  Models hardened Keychain.swift, AccountCell.swift, AccountsViewController.swift,
//  AccountSearchResultsViewController.swift, and ImportFlow*.swift
// ============================================================================

module HardenedMigrationAndKeychain {

  const MAX_UINT64: nat := 18446744073709551615

  // Account payload (identity for deduplication excludes persistentRef)
  datatype AccountPayload = AccountPayload(
    issuer: string,
    name: string,
    secret: seq<bv8>,
    digits: nat,
    period: nat,
    counter: nat,
    timeBased: bool
  )

  predicate ValidPayload(p: AccountPayload) {
    6 <= p.digits <= 9 &&
    1 <= p.period <= 86400 &&
    |p.secret| >= 1 &&
    p.counter <= MAX_UINT64
  }

  // Persisted Account record: persistentRef is a non-null nat (NEVER optional/nil!).
  datatype PersistedAccount = PersistedAccount(
    persistentRef: nat,
    payload: AccountPayload
  )

  datatype ImportStage = Idle | CollectingPasscode | ConfirmingImport(inFlight: bool)

  predicate NoDupSeq<T(==)>(s: seq<T>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
  }

  function SetOfSeq<T(==)>(s: seq<T>): set<T> {
    set i | 0 <= i < |s| :: s[i]
  }

  function RemoveFromSeq<T(==, !new)>(s: seq<T>, x: T): seq<T>
    ensures forall y :: y in RemoveFromSeq(s, x) <==> (y in s && y != x)
  {
    if |s| == 0 then []
    else
      var tail := RemoveFromSeq(s[1..], x);
      if s[0] == x then tail else [s[0]] + tail
  }

  lemma RemoveFromSeqNoDup<T(!new)>(s: seq<T>, x: T)
    requires NoDupSeq(s)
    ensures NoDupSeq(RemoveFromSeq(s, x))
  {
    if |s| == 0 {
    } else {
      assert NoDupSeq(s[1..]) by {
        forall i, j | 0 <= i < j < |s[1..]|
          ensures s[1..][i] != s[1..][j]
        {
          assert s[1..][i] == s[i + 1] && s[1..][j] == s[j + 1];
        }
      }
      RemoveFromSeqNoDup(s[1..], x);
      var tail := RemoveFromSeq(s[1..], x);
      if s[0] != x {
        assert s[0] !in s[1..] by {
          if s[0] in s[1..] {
            var k :| 0 <= k < |s[1..]| && s[1..][k] == s[0];
            assert s[k + 1] == s[0];
          }
        }
        assert s[0] !in tail;
        var res := [s[0]] + tail;
        forall i, j | 0 <= i < j < |res|
          ensures res[i] != res[j]
        {
          if i == 0 {
            assert res[j] == tail[j - 1] && res[j] in tail;
          } else {
            assert res[i] == tail[i - 1] && res[j] == tail[j - 1];
          }
        }
      }
    }
  }

  lemma RemoveFromSeqSet<T(!new)>(s: seq<T>, x: T)
    ensures SetOfSeq(RemoveFromSeq(s, x)) == SetOfSeq(s) - {x}
  {
    var r := RemoveFromSeq(s, x);
    forall y ensures y in SetOfSeq(r) <==> y in (SetOfSeq(s) - {x}) {
      assert y in SetOfSeq(r) <==> y in r;
      assert y in SetOfSeq(s) <==> y in s;
    }
  }

  lemma AppendSeqSet<T(!new)>(s: seq<T>, x: T)
    ensures SetOfSeq(s + [x]) == SetOfSeq(s) + {x}
  {
    var s' := s + [x];
    forall y ensures y in SetOfSeq(s') <==> y in (SetOfSeq(s) + {x}) {
      assert y in SetOfSeq(s') <==> y in s';
      assert y in SetOfSeq(s) <==> y in s;
    }
  }

  class HardenedAccountStore {
    var keychainStore: map<nat, PersistedAccount>
    var uiAccounts: map<nat, PersistedAccount>
    var uiOrder: seq<nat>
    var searchResults: seq<nat> // stores immutable persistentRefs, NEVER raw table indices!
    var nextRef: nat
    var importStage: ImportStage
    var inboxFileExists: bool

    ghost predicate Valid()
      reads this
    {
      // 1. Strict Keychain <-> UI equality (including every HOTP counter!)
      keychainStore == uiAccounts &&
      // 2. Non-null, self-consistent, fresh persistentRef invariant + valid payloads
      (forall r :: r in keychainStore ==>
        keychainStore[r].persistentRef == r &&
        r < nextRef &&
        ValidPayload(keychainStore[r].payload)) &&
      // 3. Bijective UI row order with Keychain keys
      NoDupSeq(uiOrder) &&
      SetOfSeq(uiOrder) == keychainStore.Keys &&
      // 4. Search-index-to-persistentRef identity preservation
      NoDupSeq(searchResults) &&
      (forall i :: 0 <= i < |searchResults| ==> searchResults[i] in keychainStore) &&
      // 5. Guaranteed Inbox cleanup invariant
      (importStage == Idle ==> !inboxFileExists)
    }

    constructor ()
      ensures Valid()
      ensures keychainStore == map[] && uiOrder == [] && searchResults == []
      ensures importStage == Idle && !inboxFileExists
    {
      keychainStore := map[];
      uiAccounts := map[];
      uiOrder := [];
      searchResults := [];
      nextRef := 0;
      importStage := Idle;
      inboxFileExists := false;
    }

    // Transactional single-account insertion with non-null persistentRef.
    method InsertAccount(p: AccountPayload, kcSucceeds: bool)
      returns (ok: bool, ref: nat)
      requires Valid()
      requires ValidPayload(p)
      modifies this
      ensures Valid()
      ensures ok <==> kcSucceeds
      ensures ok ==>
        ref in keychainStore &&
        ref !in old(keychainStore) &&
        keychainStore[ref] == PersistedAccount(ref, p) &&
        uiAccounts[ref] == PersistedAccount(ref, p)
      ensures !ok ==>
        keychainStore == old(keychainStore) &&
        uiAccounts == old(uiAccounts) &&
        uiOrder == old(uiOrder)
    {
      if !kcSucceeds {
        ok := false;
        ref := 0;
        return;
      }

      ref := nextRef;
      assert ref !in keychainStore;
      assert ref !in uiOrder;
      var rec := PersistedAccount(ref, p);
      keychainStore := keychainStore[ref := rec];
      uiAccounts := uiAccounts[ref := rec];
      AppendSeqSet(uiOrder, ref);
      uiOrder := uiOrder + [ref];
      nextRef := nextRef + 1;
      ok := true;
    }

    // Write-ahead HOTP counter increment: persists to Keychain BEFORE in-memory UI commit!
    // Eliminates AccountCell pre-Keychain mutation desync ([IOS-03]).
    method IncrementHOTP(ref: nat, kcSucceeds: bool) returns (ok: bool)
      requires Valid()
      requires ref in keychainStore
      requires !keychainStore[ref].payload.timeBased
      modifies this
      ensures Valid()
      ensures keychainStore.Keys == old(keychainStore.Keys)
      ensures ref in keychainStore && ref in uiAccounts
      ensures ok <==> (kcSucceeds && old(keychainStore[ref].payload.counter) < MAX_UINT64)
      ensures ok ==>
        keychainStore[ref].payload.counter == old(keychainStore[ref].payload.counter) + 1 &&
        uiAccounts[ref].payload.counter == keychainStore[ref].payload.counter
      ensures !ok ==>
        keychainStore == old(keychainStore) &&
        uiAccounts == old(uiAccounts)
    {
      var cur := keychainStore[ref];
      if !kcSucceeds || cur.payload.counter == MAX_UINT64 {
        ok := false;
        return;
      }

      var updatedPayload := cur.payload.(counter := cur.payload.counter + 1);
      var updatedRec := PersistedAccount(ref, updatedPayload);
      // Persist to Keychain FIRST, then commit UI mirror:
      keychainStore := keychainStore[ref := updatedRec];
      uiAccounts := uiAccounts[ref := updatedRec];
      ok := true;
    }

    // Update search filter using live persistentRefs only.
    method UpdateSearchResults(matchingRefs: seq<nat>)
      requires Valid()
      requires NoDupSeq(matchingRefs)
      requires forall i :: 0 <= i < |matchingRefs| ==> matchingRefs[i] in keychainStore
      modifies this
      ensures Valid()
      ensures searchResults == matchingRefs
    {
      searchResults := matchingRefs;
    }

    // HOTP increment from AccountSearchResultsViewController: resolves immutable
    // persistentRef from searchResults[searchIdx], preserving identity across reorders!
    method IncrementHOTPFromSearch(searchIdx: nat, kcSucceeds: bool)
      returns (ok: bool, targetRef: nat)
      requires Valid()
      requires searchIdx < |searchResults|
      requires !keychainStore[searchResults[searchIdx]].payload.timeBased
      modifies this
      ensures Valid()
      ensures targetRef == old(searchResults[searchIdx])
      ensures ok ==>
        targetRef in keychainStore &&
        keychainStore[targetRef].payload.counter == old(keychainStore[targetRef].payload.counter) + 1 &&
        uiAccounts[targetRef].payload.counter == keychainStore[targetRef].payload.counter
      ensures !ok ==>
        keychainStore == old(keychainStore) && uiAccounts == old(uiAccounts)
    {
      targetRef := searchResults[searchIdx];
      ok := IncrementHOTP(targetRef, kcSucceeds);
    }

    // Delete by immutable persistentRef (eliminates stale IndexPath wrong-delete race!).
    // Even if uiOrder shifts between failure and retry, DeleteAccountByRef NEVER deletes
    // a different account or traps out of bounds!
    method DeleteAccountByRef(ref: nat, kcSucceeds: bool) returns (ok: bool)
      requires Valid()
      modifies this
      ensures Valid()
      ensures ok <==> (ref in old(keychainStore) && kcSucceeds)
      ensures ok ==>
        ref !in keychainStore &&
        ref !in uiAccounts &&
        (forall other :: other != ref && other in old(keychainStore) ==>
          other in keychainStore && keychainStore[other] == old(keychainStore[other]))
      ensures !ok ==>
        keychainStore == old(keychainStore) &&
        uiAccounts == old(uiAccounts) &&
        uiOrder == old(uiOrder) &&
        searchResults == old(searchResults)
    {
      if ref !in keychainStore || !kcSucceeds {
        ok := false;
        return;
      }

      // Delete from Keychain FIRST, then update UI, order, and search projection:
      var oldSearch := searchResults;
      keychainStore := keychainStore - {ref};
      uiAccounts := uiAccounts - {ref};
      RemoveFromSeqNoDup(uiOrder, ref);
      RemoveFromSeqSet(uiOrder, ref);
      uiOrder := RemoveFromSeq(uiOrder, ref);
      RemoveFromSeqNoDup(oldSearch, ref);
      searchResults := RemoveFromSeq(oldSearch, ref);
      forall i | 0 <= i < |searchResults|
        ensures searchResults[i] in keychainStore
      {
        assert searchResults[i] in searchResults;
        assert searchResults[i] in oldSearch && searchResults[i] != ref;
        var j :| 0 <= j < |oldSearch| && oldSearch[j] == searchResults[i];
        assert oldSearch[j] in old(keychainStore);
      }
      ok := true;
    }

    // Prewarm reload when device may be locked (fixes [IOS-09] saved-order wipe!).
    method ReloadFromKeychain(deviceUnlocked: bool) returns (readSucceeded: bool)
      requires Valid()
      modifies this
      ensures Valid()
      ensures readSucceeded <==> deviceUnlocked
      ensures !deviceUnlocked ==> uiOrder == old(uiOrder) && keychainStore == old(keychainStore)
    {
      if !deviceUnlocked {
        // Explicit Keychain error path: NEVER treat errSecInteractionNotAllowed as []!
        readSucceeded := false;
        return;
      }
      readSucceeded := true;
    }

    // --- Migration Import Flow & Guaranteed Inbox Cleanup ---

    method BeginMigrationImport() returns (started: bool)
      requires Valid()
      modifies this
      ensures Valid()
      ensures started <==> old(importStage) == Idle
      ensures started ==> importStage == CollectingPasscode && inboxFileExists
    {
      if importStage != Idle {
        started := false;
        return;
      }
      importStage := CollectingPasscode;
      inboxFileExists := true;
      started := true;
    }

    method AdvanceToConfirmation() returns (ok: bool)
      requires Valid()
      modifies this
      ensures Valid()
      ensures ok <==> old(importStage) == CollectingPasscode
      ensures ok ==> importStage == ConfirmingImport(false)
    {
      if importStage != CollectingPasscode {
        ok := false;
        return;
      }
      importStage := ConfirmingImport(false);
      ok := true;
    }

    // Guaranteed Inbox cleanup on cancel, error, or abrupt dismissal from ANY stage.
    method CleanupInboxAndDismiss()
      requires Valid()
      modifies this
      ensures Valid()
      ensures importStage == Idle
      ensures !inboxFileExists
    {
      inboxFileExists := false;
      importStage := Idle;
    }

    predicate PayloadExistsInStore(p: AccountPayload)
      reads this
    {
      exists r :: r in keychainStore && keychainStore[r].payload == p
    }

    // Deduplicates candidates BOTH against existing Keychain accounts AND within the
    // decrypted archive itself (fixes ImportFlowViews duplicate-within-archive bug!).
    method DedupCandidates(candidates: seq<AccountPayload>)
      returns (unique: seq<AccountPayload>)
      requires Valid()
      ensures NoDupSeq(unique)
      ensures forall i :: 0 <= i < |unique| ==>
        ValidPayload(unique[i]) && !PayloadExistsInStore(unique[i])
    {
      unique := [];
      var i := 0;
      while i < |candidates|
        invariant 0 <= i <= |candidates|
        invariant NoDupSeq(unique)
        invariant forall k :: 0 <= k < |unique| ==>
          ValidPayload(unique[k]) && !PayloadExistsInStore(unique[k])
      {
        var c := candidates[i];
        if ValidPayload(c) {
          var alreadyInStore := exists r :: r in keychainStore && keychainStore[r].payload == c;
          var alreadyInBatch := c in unique;
          if !alreadyInStore && !alreadyInBatch {
            unique := unique + [c];
          }
        }
        i := i + 1;
      }
    }

    // Atomic migration import:
    //  1. Double-tap guard: rejects re-entrant confirm when inFlight == true or Idle.
    //  2. Deduplicates against existing accounts AND within the archive.
    //  3. Stages Keychain inserts; if failure occurs at failAtIndex, EXPLICITLY ROLLS BACK
    //     all staged Keychain keys so zero partial state remains!
    //  4. Unconditionally deletes Inbox file and transitions to Idle on EVERY exit path!
    method AtomicImportWithRollbackAndCleanup(
      candidates: seq<AccountPayload>,
      failAtIndex: int // < 0 means all Keychain inserts succeed; >= 0 injects failure at step failAtIndex
    ) returns (ok: bool, importedCount: nat)
      requires Valid()
      modifies this
      ensures Valid()
      ensures old(importStage) == ConfirmingImport(false) ==>
        importStage == Idle && !inboxFileExists
      ensures old(importStage) != ConfirmingImport(false) ==>
        !ok && importedCount == 0 &&
        keychainStore == old(keychainStore) &&
        uiAccounts == old(uiAccounts) &&
        uiOrder == old(uiOrder)
      ensures !ok ==>
        keychainStore == old(keychainStore) &&
        uiAccounts == old(uiAccounts) &&
        uiOrder == old(uiOrder) &&
        importedCount == 0
    {
      // Double-tap / wrong-phase guard!
      if importStage != ConfirmingImport(false) {
        ok := false;
        importedCount := 0;
        return;
      }

      // Transition immediately to inFlight = true to block concurrent second tap
      importStage := ConfirmingImport(true);

      var unique := DedupCandidates(candidates);
      var origStore := keychainStore;
      var origOrder := uiOrder;
      var stagedRefs: seq<nat> := [];
      var idx := 0;
      var failed := false;

      while idx < |unique| && !failed
        invariant 0 <= idx <= |unique|
        invariant Valid()
        invariant importStage == ConfirmingImport(true)
        invariant origStore.Keys <= keychainStore.Keys
        invariant forall r :: r in origStore ==> keychainStore[r] == origStore[r]
        invariant NoDupSeq(stagedRefs)
        invariant SetOfSeq(stagedRefs) == keychainStore.Keys - origStore.Keys
        invariant |stagedRefs| == idx
        invariant uiOrder == origOrder + stagedRefs
        invariant searchResults == old(searchResults)
        decreases |unique| - idx, !failed
      {
        if failAtIndex >= 0 && idx == failAtIndex {
          failed := true;
        } else {
          var r := nextRef;
          assert r !in keychainStore;
          assert r !in origStore;
          assert r !in SetOfSeq(stagedRefs);
          assert r !in stagedRefs;
          assert r !in SetOfSeq(uiOrder);
          assert r !in uiOrder;
          var rec := PersistedAccount(r, unique[idx]);
          keychainStore := keychainStore[r := rec];
          uiAccounts := uiAccounts[r := rec];
          AppendSeqSet(uiOrder, r);
          uiOrder := uiOrder + [r];
          AppendSeqSet(stagedRefs, r);
          stagedRefs := stagedRefs + [r];
          nextRef := nextRef + 1;
          idx := idx + 1;
        }
      }

      if failed {
        // Transactional rollback: remove every staged key from Keychain & UI!
        var k := |stagedRefs|;
        assert stagedRefs[..k] == stagedRefs;
        while k > 0
          invariant 0 <= k <= |stagedRefs|
          invariant Valid()
          invariant importStage == ConfirmingImport(true)
          invariant origStore.Keys <= keychainStore.Keys
          invariant forall r :: r in origStore ==> keychainStore[r] == origStore[r]
          invariant SetOfSeq(stagedRefs[..k]) == keychainStore.Keys - origStore.Keys
          invariant uiOrder == origOrder + stagedRefs[..k]
          invariant searchResults == old(searchResults)
          decreases k
        {
          k := k - 1;
          var refToUndo := stagedRefs[k];
          assert stagedRefs[..k + 1] == stagedRefs[..k] + [refToUndo];
          AppendSeqSet(stagedRefs[..k], refToUndo);
          assert refToUndo in SetOfSeq(stagedRefs[..k + 1]);
          assert refToUndo in keychainStore;
          assert refToUndo !in origStore;
          assert refToUndo !in stagedRefs[..k] by {
            if refToUndo in stagedRefs[..k] {
              var m :| 0 <= m < k && stagedRefs[m] == refToUndo;
              assert stagedRefs[m] == stagedRefs[k];
            }
          }
          assert refToUndo !in SetOfSeq(stagedRefs[..k]);
          assert refToUndo !in origOrder by {
            if refToUndo in origOrder {
              assert refToUndo in SetOfSeq(origOrder);
              assert refToUndo in origStore;
            }
          }
          assert uiOrder == (origOrder + stagedRefs[..k]) + [refToUndo];
          assert refToUndo !in (origOrder + stagedRefs[..k]);
          assert refToUndo !in SetOfSeq(origOrder + stagedRefs[..k]);
          AppendSeqSet(origOrder + stagedRefs[..k], refToUndo);
          keychainStore := keychainStore - {refToUndo};
          uiAccounts := uiAccounts - {refToUndo};
          assert uiOrder[..|uiOrder| - 1] == origOrder + stagedRefs[..k];
          uiOrder := uiOrder[..|uiOrder| - 1];
        }
        assert stagedRefs[..0] == [];
        assert keychainStore.Keys == origStore.Keys;
        assert keychainStore == origStore;
        assert uiOrder == origOrder;
        // Guaranteed Inbox cleanup even on rollback!
        inboxFileExists := false;
        importStage := Idle;
        ok := false;
        importedCount := 0;
        return;
      }

      // Commit succeeded: guaranteed Inbox cleanup and one-shot transition to Idle!
      inboxFileExists := false;
      importStage := Idle;
      ok := true;
      importedCount := |stagedRefs|;
    }
  }
}
