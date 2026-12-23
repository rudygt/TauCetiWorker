"""Ask the round's leanboost session for a build on its remote server and print the reply.

    python remote_checks.py SESSION_DIR SECONDS < request.json

A process of its own, so that `leanmr-verify` can stop it: the session stops the remote work when this is gone."""

import json
import sys
from pathlib import Path

from leanboost.session import session_rpc

if __name__ == "__main__":
    print(json.dumps(session_rpc(Path(sys.argv[1]), json.load(sys.stdin), float(sys.argv[2]))))
