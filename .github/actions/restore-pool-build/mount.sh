#!/usr/bin/env bash
# Mount the restored pool build image on `.lake`, in place of the empty
# filesystem that `free-disk-space` put there. The proof profile runs this file
# on its own, because it checks out revisions that may predate the action.
set -euo pipefail
lake="$GITHUB_WORKSPACE/.lake"
image="$RUNNER_TEMP/lean-pool-lake.btrfs"
if [ -n "$(ls -A "$lake" 2> /dev/null)" ]; then
  echo "::error::$lake is not empty: restore the pool build before anything writes there."
  exit 1
fi
if mountpoint -q "$lake"; then
  empty=$(findmnt -no SOURCE "$lake")
  sudo umount "$lake"
  sudo losetup -d "$empty"
fi
mv -f "$RUNNER_TEMP/lean-pool-build.btrfs" "$image"
# The saved file ends where its data does; let the filesystem grow again.
truncate -s 100G "$image"
device=$(sudo losetup --find --show --direct-io=on "$image")
mkdir -p "$lake"
sudo mount -o compress-force=zstd:1,noatime,discard=async "$device" "$lake"
sudo btrfs filesystem resize max "$lake"
df -h / "$lake"
