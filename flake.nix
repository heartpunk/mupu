{
  description = "MUPU Lean and Bazel development environment";

  inputs = {
    ifrl.url = "github:heartpunk/ifrl/e976728d8d315092bd9ada34cb7f0c70639ba284";
    ayxg = { url = "github:heartpunk/ayxg/ba92bb3094390fce6b3d361d86d98f955d377463"; flake = false; };
    fsoa = { url = "github:heartpunk/fsoa/94d999ec42b2f0133ad279c82f560482fde6c022"; flake = false; };
    myvu = { url = "github:heartpunk/myvu/6145b82cd009a84730c90711bec9fe1c64acc86a"; flake = false; };
    oqqo = { url = "github:heartpunk/oqqo/ad6be06a3e4da6b3a0572b1d384f206509dd5fde"; flake = false; };
    # UTEM main lacks MODULE.bazel. Use its public source-owned Bazel graph.
    utem = { url = "github:heartpunk/utem/c58bf72375db2f0cf52fd2f0460fb611e1627a1d"; flake = false; };
    wruh = { url = "github:heartpunk/wruh/9b61bbebe4b23b5cf64b02471c12f92523b988a8"; flake = false; };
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
