"""Fetching a repository at a pinned commit, for the tools that the checks
build once into a cache: Berkeley TestFloat (`testfloat.py`) and AFL++
(`afl.py`). Git checks the fetched commit's hash."""

import os
import subprocess
import time
from pathlib import Path


def git_env() -> dict[str, str]:
    # A commit hook sets GIT_DIR, GIT_INDEX_FILE and others for this
    # repository; the fetches and builds of other repositories must not see
    # them.
    return {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}


def fetch(url: str, commit: str, into: Path):
    """Checks out `commit` of the repository at `url` into `into`."""
    run = ["git", "-C", str(into)]
    subprocess.run(["git", "init", "-q", str(into)], check=True, env=git_env())
    for attempt in range(5):
        if attempt:
            time.sleep(10)
        fetched = subprocess.run(
            [*run, "fetch", "-q", "--depth", "1", url, commit],
            check=False,
            env=git_env(),
        )
        if fetched.returncode == 0:
            break
    else:
        raise RuntimeError(f"cannot fetch {url} at {commit}")
    subprocess.run([*run, "checkout", "-q", commit], check=True, env=git_env())
