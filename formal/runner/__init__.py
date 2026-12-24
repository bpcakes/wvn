"""Shared paths and local tool discovery for the verification runner."""
import os
from pathlib import Path
import shutil


ROOT = Path(__file__).resolve().parents[1]
RFC = ROOT.parent / "docs" / "architecture-rfc.md"
PROTOCOL = ROOT.parent / "docs" / "protocol-spec.md"
VECTORS = ROOT.parent / "docs" / "vectors" / "verify_ring0_vectors.py"
GLOSSARY = ROOT.parent / "GLOSSARY.md"
MISE = Path(os.getenv("MISE_DATA_DIR", Path.home() / ".local/share/mise")) / "installs"


def find_tool(variable, *defaults):
    candidates = [os.environ[variable]] if variable in os.environ else defaults
    for name in candidates:
        if name:
            path = Path(name).expanduser()
            if path.is_file():
                return str(path.absolute())
            if variable != "TLA2TOOLS_JAR" and shutil.which(str(name)):
                return shutil.which(str(name))
    raise RuntimeError(f"Set {variable} to a usable path. See formal/README.md.")


def homebrew_executable(formula, name):
    """Locate a keg without invoking the package manager."""
    prefix = os.environ.get("HOMEBREW_PREFIX")
    if prefix:
        root = Path(prefix).expanduser()
    else:
        brew = shutil.which("brew")
        if not brew:
            return None
        # The bin entry can be a symlink into Homebrew's own source tree.
        root = Path(brew).absolute().parent.parent
    return root / "opt" / formula / "bin" / name


def openssl():
    return find_tool("OPENSSL", homebrew_executable("openssl@4", "openssl"), "openssl")
