#!/usr/bin/env bash
# SPDX-License-Identifier: ISC
set -euo pipefail

: "${PR_NUM:?PR_NUM required}"
: "${VULN_ID:?VULN_ID required}"
: "${TARGET_SHA:?TARGET_SHA required}"
: "${PHASE:?PHASE required}"
: "${SIM_UDID:?SIM_UDID required}"
: "${DD_DIR:?DD_DIR required}"

if [[ ! "${TARGET_SHA}" =~ ^[0-9a-f]{40}$ ]]; then
  echo "Invalid TARGET_SHA format: ${TARGET_SHA}" >&2
  exit 1
fi

git checkout --force --detach "${TARGET_SHA}"
git clean -fd

actual_sha="$(git rev-parse HEAD)"
if [[ "${actual_sha}" != "${TARGET_SHA}" ]]; then
  echo "SHA mismatch: expected ${TARGET_SHA}, got ${actual_sha}" >&2
  exit 1
fi

if [[ "${PHASE}" == "commit1" ]]; then
  changed_files="$(git diff --name-only HEAD~1 HEAD)"
  echo "Commit 1 changed files:"
  echo "${changed_files}"
  if [[ -z "${changed_files}" ]]; then
    echo "Commit 1 changed no files" >&2
    exit 1
  fi
  while IFS= read -r path; do
    case "${path}" in
      TofuTests/*) ;;
      *)
        echo "Commit 1 modified non-test file: ${path}" >&2
        exit 1
        ;;
    esac
  done <<< "${changed_files}"
fi

log_file="/tmp/tofu-pr${PR_NUM}-${PHASE}.log"
set +e
xcodebuild test \
  -project Tofu.xcodeproj \
  -scheme Tofu \
  -destination "id=${SIM_UDID}" \
  -only-testing:TofuTests \
  -derivedDataPath "${DD_DIR}" \
  -skipPackagePluginValidation \
  CODE_SIGN_IDENTITY=- \
  DEVELOPMENT_TEAM="" 2>&1 | tee "${log_file}"
rc="${PIPESTATUS[0]}"
set -e

verdict="OTHER"
if grep -q '\*\* TEST SUCCEEDED \*\*' "${log_file}"; then
  verdict="TEST SUCCEEDED"
elif grep -q '\*\* TEST FAILED \*\*' "${log_file}"; then
  verdict="TEST FAILED"
fi

summary_line="$(grep -E "Executed [0-9]+ tests?, with [0-9]+ failures?" "${log_file}" | tail -n 1 | xargs || true)"
short_sha="${TARGET_SHA:0:7}"

if [[ -n "${RESULTS_LOG:-}" ]]; then
  printf '%s|%s|%s|%s|%s|%s\n' "${PR_NUM}" "${VULN_ID}" "${short_sha}" "${rc}" "${verdict}" "${summary_line}" >> "${RESULTS_LOG}"
fi

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  printf '| #%s | `%s` | `%s` | `%s` | **%s** | %s |\n' \
    "${PR_NUM}" "${VULN_ID}" "${short_sha}" "${rc}" "${verdict}" "${summary_line}" >> "${GITHUB_STEP_SUMMARY}"
fi

exit "${rc}"
