/-
Revisió final, etapa 4. Ponts entre alguns enunciats de l'article i les declaracions del paquet.
Fitxer nou, a part del paquet: importa els mòduls acceptats i no en modifica cap.
Lean 4.37.1.   Ús, amb el paquet compilat:  LEAN_PATH=<carpeta del paquet> lean RevisioEtapa4.lean
-/
import SegonaFonamentacio
import CatStretze
import CatSdegenerat
import CatSmodel
import CatSretorn
import CatSclausules
namespace Fonaments.Revisio4
open Fonaments CAF CatS
set_option autoImplicit false

/-! ## 4.10 i 4.18: el tipus buit -/

/-- L'enunciat de `Deu.consistencia` el compleix el tipus buit: tot sol, no diu que hi hagi cap model. -/
theorem enunciat_buit : ∃ C : Model Empty, ∀ B, Deu.Val2 C B :=
  ⟨⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False⟩, by
    intro B; cases B <;> simp only [Deu.Val2] <;>
      first | exact ⟨fun τ => (τ 0).elim, fun τ => (τ 0).elim⟩ | exact fun τ => (τ 0).elim | exact fun _ _ _ _ τ => (τ 0).elim⟩

/-- Σ₂ té un model no buit. És el contingut de `Deu.base`. -/
theorem consistencia_no_buida : ∃ (W : Type) (C : Model W), Nonempty W ∧ ∀ B, Deu.Val2 C B := by
  obtain ⟨U, M, r, h⟩ := Deu.base
  refine ⟨U, M, ⟨r 0⟩, fun B => (Deu.valIff2 M r B).mpr ?_⟩
  obtain ⟨⟨a, b, c, d, e⟩, k, a6, p, a10, a11, a12, sr⟩ := h r
  cases B with
  | A1 => exact ⟨a, b⟩
  | A2 => exact c
  | A5 => exact ⟨d, e⟩
  | K => exact k
  | A6 => exact a6
  | P => exact p
  | A10 => exact a10
  | A11 => exact a11
  | A12 => exact a12
  | SR => exact sr

/-- Els contramodels de 4.18 no poden ser buits. -/
theorem contra2_no_buit {W : Type} {C : Model W} {B : Deu.Blc2} (h : Deu.Sense2 C B) : Nonempty W := by
  apply Classical.byContradiction; intro n
  have v : ∀ τ : Nom → W, False := fun τ => n ⟨τ 0⟩
  apply h.2
  cases B <;> simp only [Deu.Val2] <;>
    first | exact ⟨fun τ => (v τ).elim, fun τ => (v τ).elim⟩ | exact fun τ => (v τ).elim | exact fun _ _ _ _ τ => (v τ).elim

/-! ## 5.3 amb els blocs literals -/
theorem tipus_blocs {W : Type} {C : Model W} {m : Noms W}
    (h : ∀ B ∈ ([.A1, .A2, .A5, .K, .E1, .E3] : List Tretze.Blc), Tretze.Val C m B) : F2 C m := by
  let τ : Nom → W := fun _ => m.I
  have a1 := h .A1 (by decide); have a5 := h .A5 (by decide)
  have f1 : F1 C τ := ⟨⟨a1.1 τ, a1.2 τ, h .A2 (by decide) τ, a5.1 τ, a5.2 τ⟩, h .K (by decide) τ⟩
  exact tipatgeE3 f1 m ((e1G_iff (lleis f1) _ m).mp (h .E1 (by decide))) ((e3G_iff (lleis f1) _ m).mp (h .E3 (by decide)))

/-! ## B.3: una sola instància -/
theorem una_instancia {W : Type} {C : Model W} {m : Noms W} (h : ∀ B ∈ Tretze.Gam, Tretze.Val C m B)
    (h1 : Tretze.Val' (discModel C m) (CatS.Complet.senseH2 CatS.Complet.paramTria CatS.Complet.signTria CatS.Complet.cosTria)) :
    Tretze.Val C m .AC := by
  intro τ
  let s := Tretze.nouDe h τ
  rcases CatS.Degenerat.dicotomia s with d0 | t
  · exact CatS.Eleccio.eleccioDeH1 s d0 h1
  · refine (CatS.Eleccio.epiN _).mpr fun X oX Y oY f hf _ => ?_
    obtain ⟨g, hg, _⟩ := (t X oX).2 Y oY
    obtain ⟨_, _, un⟩ := (t Y oY).2 Y oY
    exact ⟨g, hg, ((CAF.Suficient.dl s).graf hg hf).mpr ((un _ ((CAF.Suficient.dl s).tancat hg hf)).trans (un Y oY).symm)⟩

/-! ## 5.9: de (S1), (S2) i (S3), com són a l'article, a la interfície `Extensiva` -/
section Extensivitat
variable {U : Type} {M : Model U} {ρ : Nom → U}

/-- Si `C` és `n·T` i `S` és la suma de `C` i `T`, `S` és `(n+1)·T`. -/
theorem copot_suc (b : F1 M ρ) {T C S a j : U} {n : Nat} {ι : Fin n → U} (cp : Copot M T C n ι)
    (hS : Suma M S a j C T) : ∃ κ : Fin (n+1) → U, Copot M T S (n+1) κ := by
  let L := (lleis b).lleis
  refine ⟨snoc (fun k => L.mul (ι k) a) j, (lleis b).estableCod hS.2.1.2, ?_, ?_⟩
  · intro k; rcases fin_cases k with ⟨k', rfl⟩ | rfl
    · rw [snoc_up]; exact L.tancat (cp.2.1 k') hS.1
    · rw [snoc_top]; exact hS.2.1
  · intro X hX x hx
    obtain ⟨u, ⟨hu, eu⟩, uu⟩ := cp.2.2 X hX (fun k => x (up k)) (fun k => hx _)
    obtain ⟨h, ⟨hh, e1, e2⟩, uh⟩ := hS.2.2 X hX u (x (top n)) hu (hx _)
    refine ⟨h, ⟨hh, ?_⟩, ?_⟩
    · intro k; rcases fin_cases k with ⟨k', rfl⟩ | rfl
      · rw [snoc_up]
        apply (L.graf (L.tancat (cp.2.1 k') hS.1) hh).mpr
        rw [L.assoc (cp.2.1 k') hS.1 hh, (L.graf hS.1 hh).mp e1]
        exact (L.graf (cp.2.1 k') hu).mp (eu k')
      · rw [snoc_top]; exact e2
    · intro h' hh' c
      have ct := c (top n); rw [snoc_top] at ct
      refine uh h' hh' ?_ ct
      have : L.mul a h' = u := by
        apply uu _ (L.tancat hS.1 hh')
        intro k
        have ck := c (up k); rw [snoc_up] at ck
        apply (L.graf (cp.2.1 k) (L.tancat hS.1 hh')).mpr
        rw [← L.assoc (cp.2.1 k) hS.1 hh']
        exact (L.graf (L.tancat (cp.2.1 k) hS.1) hh').mp ck
      exact (L.graf hS.1 hh').mpr this

/-- (S1) i (S2), amb l'objecte inicial i sense cap tria, donen la interfície `Extensiva`. -/
theorem extensiva_de (b : F1 M ρ) {T : U} (tT : CatS.Terminal M T)
    (fib : ∀ A B C f g, H M f A C → H M g B C → ∃ P p q, Fibrat M P p q A B C f g) (ini : ∃ Z, Inicial M Z)
    (sum : ∀ A B, O M A → O M B → ∃ S i j, Suma M S i j A B ∧ Disjunta M S i j A B ∧ Estable M S i j A B) :
    ∃ E : Extensiva M ρ, E.T = T := by
  have c : ∀ n, ∃ C, ∃ ι : Fin n → U, Copot M T C n ι := by
    intro n; induction n with
    | zero =>
      obtain ⟨Z, oZ, hZ⟩ := ini
      refine ⟨Z, fun k => k.elim0, oZ, fun k => k.elim0, fun X hX x _ => ?_⟩
      obtain ⟨f, hf, uf⟩ := hZ X hX
      exact ⟨f, ⟨hf, fun k => k.elim0⟩, fun h' hh' _ => uf h' hh'⟩
    | succ n ih =>
      obtain ⟨C, ι, cp⟩ := ih
      obtain ⟨S, a, j, hS, _⟩ := sum C T cp.1 tT.1
      obtain ⟨κ, hκ⟩ := copot_suc b cp hS
      exact ⟨S, κ, hκ⟩
  exact ⟨⟨T, fun n => (c n).choose, fun n => (c n).choose_spec.choose, b, tT, fib, sum,
    fun n => (c n).choose_spec.choose_spec⟩, rfl⟩

/-- **5.9**, amb les hipòtesis de l'article: els vuit blocs, l'equivalència amb les discretes i les
cinc equivalències entre blocs. -/
theorem teorema59 (b : F1 M ρ) {T : U} (tT : CatS.Terminal M T)
    (fib : ∀ A B C f g, H M f A C → H M g B C → ∃ P p q, Fibrat M P p q A B C f g) (ini : ∃ Z, Inicial M Z)
    (sum : ∀ A B, O M A → O M B → ∃ S i j, Suma M S i j A B ∧ Disjunta M S i j A B ∧ Estable M S i j A B)
    (sep : Separa M T) :
    ∃ E : Extensiva M ρ, E.T = T ∧ (∀ σ, CatS.Model.Tercera (cat M) σ (noms E)) ∧
      Equivalencia (lleis E.s1).lleis (CatS.Retorn.lleisD E) (CatS.Retorn.F E) ∧
      ∀ (r : Nom → U) (σ : Nom → Ftr M) {p : Formula}, Tipada buit p →
        (satisfaccio (discModel (cat M) (noms E)) σ p ↔ satisfaccio M r p) := by
  obtain ⟨E, hE⟩ := extensiva_de b tT fib ini sum
  have s : SeparaCat E := separaCat E (by rw [hE]; exact sep)
  exact ⟨E, hE, CatS.Model.terceraCat E s, (CatS.Retorn.exacta E).mp s, fun r σ _ t => CatS.Model.bloc E s r σ t⟩
end Extensivitat
end Fonaments.Revisio4
#print axioms Fonaments.Revisio4.enunciat_buit
#print axioms Fonaments.Revisio4.consistencia_no_buida
#print axioms Fonaments.Revisio4.contra2_no_buit
#print axioms Fonaments.Revisio4.tipus_blocs
#print axioms Fonaments.Revisio4.una_instancia
#print axioms Fonaments.Revisio4.copot_suc
#print axioms Fonaments.Revisio4.extensiva_de
#print axioms Fonaments.Revisio4.teorema59
