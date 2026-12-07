#!/bin/bash
# Build the project with a bounded number of concurrent SOS chunk files.
# Each PeraVerification/SosCert*Chunks*.lean file needs about 4-15 GB of memory while the kernel
# checks it; a plain `lake build` would start one job per core. Usage: tools/sos/build_sos.sh [JOBS] (default 2)
set -e
cd "$(dirname "$0")/../.."
JOBS=${1:-2}
lake build PeraVerification.SosCertA PeraVerification.SosCertA4238 \
  PeraVerification.SosCertB1Base PeraVerification.SosCertB2Base \
  PeraVerification.SosCertB14238Base PeraVerification.SosCertB24238Base
ls PeraVerification/SosCert*Chunks*.lean | sed 's#/#.#; s#\.lean$##' | \
  xargs -P "$JOBS" -I{} lake build {}
lake build
