{
  description = "MUPU Lean and Bazel development environment";

  inputs = {
    ifrl.url = "github:heartpunk/ifrl/e976728d8d315092bd9ada34cb7f0c70639ba284";
    ayxg = { url = "github:heartpunk/ayxg/c03dd2131f33d550095a13de626ec5b3369d9efa"; flake = false; };
    fsoa = { url = "github:heartpunk/fsoa/0d2d3982bb2c07f4bcabc6c4635c8da91c7f6061"; flake = false; };
    # UTEM main lacks MODULE.bazel. Use its public source-owned Bazel graph.
    utem = { url = "github:heartpunk/utem/406ecca4b01c2ec95ba3df93e6c92f7ea3631878"; flake = false; };
    wruh = { url = "github:heartpunk/wruh/11affea49fceb8de5ce2fc24a783d6d84e33800f"; flake = false; };
  };

  outputs = { ifrl, ayxg, fsoa, utem, wruh, ... }:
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
            MUPU_UTEM = utem.outPath;
            MUPU_WRUH = wruh.outPath;
          };
        });
    };
}
