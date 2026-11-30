/-!
# Settings by name

The settings of a pass, like `+overlap`, `rowkey=normal`, `cap=32` or a preset.
-/

namespace Clap.Opt

/-- The settings of a configuration `α` by name. -/
structure Settings (α : Type) where
  /-- the pass, for messages -/
  pass : String
  /-- methods `+name` and `-name` switch on and off -/
  switches : List (String × (Bool → α → α)) := []
  /-- parameters `name=value`, each with its values -/
  choices : List (String × List (String × (α → α))) := []
  /-- parameters `name=N` -/
  numbers : List (String × (Nat → α → α)) := []
  /-- names that start again from a configuration -/
  presets : List (String × α) := []

namespace Settings

variable {α : Type}

/-- Every setting, as messages list them. -/
def names (s : Settings α) : List String :=
  s.switches.map ("±" ++ ·.1) ++
    s.choices.map (fun (name, values) ↦ name ++ "=" ++ "|".intercalate (values.map (·.1))) ++
    s.numbers.map (·.1 ++ "=N") ++ s.presets.map (·.1)

/-- `config` with one setting. -/
def set (s : Settings α) (config : α) (setting : String) : Except String α :=
  let found : Option (α → α) :=
    match setting.toList, setting.splitOn "=" with
    | '+' :: name, _ => (s.switches.lookup (String.ofList name)).map (· true)
    | '-' :: name, _ => (s.switches.lookup (String.ofList name)).map (· false)
    | _, [name] => (s.presets.lookup name).map fun preset _ ↦ preset
    | _, [name, value] =>
      ((s.choices.lookup name).bind (·.lookup value)) <|>
        ((s.numbers.lookup name).bind fun f ↦ value.toNat?.map f)
    | _, _ => none
  match found with
  | some f => .ok (f config)
  | none =>
    if setting.isEmpty then .error s!"an empty {s.pass} setting" else
    .error s!"unknown {s.pass} setting {setting}, the settings are {", ".intercalate s.names}"

/-- `init` with these settings applied in order. -/
def apply (s : Settings α) (init : α) (names : List String) : Except String α :=
  names.foldlM s.set init

end Settings

end Clap.Opt
