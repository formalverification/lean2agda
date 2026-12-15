# File: scripts/lyphyser/flake.nix
#
# The toolchain of lyphyser/lean2agda at its last commit (fbd86b6), for the
# differential comparison of issue M2-10 (docs/related-work.md,
# "lyphyser/lean2agda: the comparison").  The tool names
# leanprover/lean4:v4.12.0-rc1 in its lean-toolchain; lean4-nix carries
# manifests for stable releases only, so readToolchainFile refuses that tag.
# This flake gives lean4-nix's fetchBinaryLean a manifest of its own for the
# release candidate (the tag, its commit, and the release tarball's hash),
# which fetches the official prebuilt release as the root flake's Lean is
# fetched.  It is separate from the root flake on purpose: nothing here
# enters the project's own shells.
#
# It is for x86_64-linux alone, where the comparison was measured, though
# the root flake also serves aarch64-linux and aarch64-darwin: the release
# tarball's hash below was fetched and checked for that system only, and
# the scripts beside it read /proc/loadavg and GNU time's format, which
# macOS lacks.  build.sh, run.sh and paired.sh refuse any other system
# with a message, before Nix's own "does not provide attribute".
#
#   nix develop ./scripts/lyphyser    lean, lake and git of v4.12.0-rc1
#
# build.sh, beside this file, clones the tool at its pin and builds it in
# this shell.
{
  description = "Lean v4.12.0-rc1, the toolchain of lyphyser/lean2agda at fbd86b6";

  inputs = {
    # The root flake's pins (flake.lock there), so that the fetcher and the
    # package set are the ones the project already trusts.
    nixpkgs.url = "github:NixOS/nixpkgs/a7868a727837f3c09cee2ce0ca671c76b1589fed";
    lean4-nix.url = "github:lenianiva/lean4-nix/e04ca093bca4c944f587c5e306cb5ff0c2c6ea87";
  };

  outputs = { self, nixpkgs, lean4-nix }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };

      # Modeled on lean4-nix's manifests/v4.12.0.nix.  fetchBinaryLean reads
      # the tag and the tarball's hash; the commit and the bootstrap are read
      # only by a source build, which nothing here asks for.
      manifest = {
        tag = "v4.12.0-rc1";
        # git ls-remote https://github.com/leanprover/lean4 refs/tags/v4.12.0-rc1
        rev = "e9e858a4484905a0bfe97c4f05c3924ead02eed8";
        # nix-prefetch-url of lean-4.12.0-rc1-linux.tar.zst from the release
        toolchain.x86_64-linux.hash = "sha256-0qhlGofLl5JfgPoazvMl1wVcuks5D5GC+9p9RsfgzK8=";
        bootstrap = (import "${lean4-nix}/manifests/v4.12.0.nix").bootstrap;
      };

      lean = (pkgs.callPackage "${lean4-nix}/lib/toolchain.nix" { }).fetchBinaryLean manifest;
    in {
      packages.${system} = {
        lean = lean.lean-all;
        default = lean.lean-all;
      };

      devShells.${system}.default = pkgs.mkShell {
        packages = [ lean.lean-all pkgs.git pkgs.curl pkgs.coreutils ];
        shellHook = ''
          echo "lyphyser toolchain: $(lean --version)"
        '';
      };
    };
}
