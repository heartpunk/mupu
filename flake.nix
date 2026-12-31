{
  description = "MUPU Lean and Bazel development environment";

  inputs = {
    ifrl.url = "github:heartpunk/ifrl/e976728d8d315092bd9ada34cb7f0c70639ba284";
    ayxg = { url = "github:heartpunk/ayxg/7ccb93217f972c4c59b5929ded85b0312d9e4d87"; flake = false; };
    fsoa = { url = "github:heartpunk/fsoa/5621e2b44d4a7611c4daf62e0dfbc0cc59bcd1e0"; flake = false; };
    myvu = { url = "github:heartpunk/myvu/2b1e0301c427e94eeab28f370aa19cfd45cbf51c"; flake = false; };
    oqqo = { url = "github:heartpunk/oqqo/f9018cce616790cb4fc36c3e7f76880cfb3b4c35"; flake = false; };
    # UTEM main lacks MODULE.bazel. Use its public source-owned Bazel graph.
    utem = { url = "github:heartpunk/utem/a523f36f1d78ed5839ca2fd625e8b752096d20ae"; flake = false; };
    wruh = { url = "github:heartpunk/wruh/11affea49fceb8de5ce2fc24a783d6d84e33800f"; flake = false; };
  };

  outputs = { ifrl, ayxg, fsoa, myvu, oqqo, utem, wruh, ... }:
    let
      inherit (ifrl.inputs) nixpkgs lean4-nix;
      eachSystem = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      pkgsFor = system: import nixpkgs {
        inherit system;
        overlays = [
          (lean4-nix.readToolchainFile { toolchain = ./lean-toolchain; binary = true; })
        ];
      };
    in {
      devShells = eachSystem (system:
        let
          pkgs = pkgsFor system;
          bazel = import "${ifrl}/nix/bazel.nix" { inherit pkgs; };
          # Reuse IFRL's hash-checked Mathlib artifacts for FloatLib. The
          # upstream source aliases otherwise rebuild Mathlib on every runner.
          ifrlForCI = pkgs.runCommand "mupu-ifrl" { } ''
            cp -R ${ifrl} "$out"
            chmod -R u+w "$out"
            substituteInPlace "$out/bazel/lean/floatlib/module/imports/BUILD.bazel" \
              --replace-fail 'mathlib_module_aliases(' 'lean_prebuilt_modules(package_name = "mathlib",'
          '';
        in {
          default = pkgs.mkShellNoCC {
            packages = [ bazel pkgs.lean pkgs.python312 pkgs.git ];
            MUPU_IFRL = ifrlForCI;
            MUPU_AYXG = ayxg.outPath;
            MUPU_FSOA = fsoa.outPath;
            MUPU_MYVU = myvu.outPath;
            MUPU_OQQO = oqqo.outPath;
            MUPU_UTEM = utem.outPath;
            MUPU_WRUH = wruh.outPath;
          };
        });
    };
}
