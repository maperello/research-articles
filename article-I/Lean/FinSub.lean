import CatSindepE3Cat
import Nouf56

/- Complement de la revisió 7 de l'article (30 de desembre de 2026). La subcategoria FinSub.

   No modifica cap mòdul del paquet. Certifica una part de l'observació «El paper d'(E3) a
   F_III» que segueix el teorema 7.18 de l'article.

   · `Fi N n X` : tot endomorfisme de X és una identitat, dit en el llenguatge L₃: tota
     fletxa 𝟚 → X amb els dos extrems iguals es factoritza per 𝟙.
   · Part abstracta (F1, F2, F3): `Fi` conté les discretes, és invariant per isomorfisme i
     és tancada per productes i per equalitzadors.
   · A Cat(𝒮): `fi_iff` llegeix `Fi` sobre els punts de R; les primes compleixen `Fi`.
   · `finSub` : la subestructura plena de Cat(conjunts finits) sobre `Fi`.
   · `coigExtremsF` : a FinSub(𝒮), el coigualador dels dos extrems de 𝟚 és 𝟙. -/
namespace Fonaments.CatS.FinSub
open CAF Kleene Sis Ple Prim Onze SR Suma
set_option autoImplicit false
set_option quotPrecheck false

section abstracte
variable {V : Type} {N : Model V} {σ : Nom → V}

/-- (Q; q) és un coigualador de f, g : A → B. -/
def Coig (N : Model V) (Q q f g A B : V) : Prop :=
  H N q B Q ∧ EqComp N f q g q A Q ∧
  ∀ X h, O N X → H N h B X → EqComp N f h g h A X →
    ∃ x, (H N x Q X ∧ N.com q x h) ∧ ∀ x', H N x' Q X → N.com q x' h → x' = x

/-- Tot endomorfisme de X és una identitat: tota fletxa h : 𝟚 → X amb 0;h = 1;h es
    factoritza per 𝟙. -/
def Fi (N : Model V) (n : Noms V) (X : V) : Prop :=
  ∀ h, H N h n.J X → (∀ w, N.com n.z h w → N.com n.u h w) →
    ∃ x v, H N x n.I X ∧ H N v n.J n.I ∧ N.com v x h

/-- Les discretes compleixen `Fi`. -/
theorem fiDisc {n : Noms V} {X : V} (d : Disc N n X) : Fi N n X := fun h hh _ => d h hh

variable (b : F1 N σ) {n : Noms V} (f2 : F2 N n)
local notation "K" => (lleis b).lleis
local infixl:70 " ⋄ " => (lleis b).lleis.mul
include b f2

/-- La condició dels extrems, amb la composició totalitzada. -/
theorem extrems {h X : V} (hh : H N h n.J X) :
    (∀ w, N.com n.z h w → N.com n.u h w) ↔ n.z ⋄ h = n.u ⋄ h := by
  have hz := f2.2.2.2.1
  have hu := f2.2.2.2.2.1
  constructor
  · intro e
    exact (((K).graf hu hh).mp (e _ (((K).graf hz hh).mpr rfl))).symm
  · intro e w c
    exact ((K).graf hu hh).mpr (e ▸ ((K).graf hz hh).mp c)

/-- `Fi` és invariant per isomorfisme. -/
theorem fiIso {A B : V} (iso : IsoC N A B) (pB : Fi N n B) : Fi N n A := by
  obtain ⟨i, j, hi, hj, cij, _⟩ := iso
  have hz := f2.2.2.2.1
  have hu := f2.2.2.2.2.1
  intro h hh e
  have e1 := (extrems b f2 hh).mp e
  have hh' := (K).tancat hh hi
  have e2 : n.z ⋄ (h ⋄ i) = n.u ⋄ (h ⋄ i) := by
    rw [← (K).assoc hz hh hi, ← (K).assoc hu hh hi, e1]
  obtain ⟨x, v, hx, hv, c⟩ := pB (h ⋄ i) hh' ((extrems b f2 hh').mpr e2)
  refine ⟨x ⋄ j, v, (K).tancat hx hj, hv, ((K).graf hv ((K).tancat hx hj)).mpr ?_⟩
  rw [← (K).assoc hv hx hj, ((K).graf hv hx).mp c, (K).assoc hh hi hj,
    ((K).graf hi hj).mp cij, (K).dre hh]

/-- `Fi` és tancada per productes. -/
theorem fiPrd (f3 : F3 N n) {Q p q A B : V} (P : Prd N Q p q A B) (pA : Fi N n A)
    (pB : Fi N n B) : Fi N n Q := by
  have hz := f2.2.2.2.1
  have hu := f2.2.2.2.2.1
  have oQ : O N Q := (lleis b).estableDom P.1.1
  intro h hh e
  have e1 := (extrems b f2 hh).mp e
  have hA := (K).tancat hh P.1
  have hB := (K).tancat hh P.2.1
  have eA : n.z ⋄ (h ⋄ p) = n.u ⋄ (h ⋄ p) := by
    rw [← (K).assoc hz hh P.1, ← (K).assoc hu hh P.1, e1]
  have eB : n.z ⋄ (h ⋄ q) = n.u ⋄ (h ⋄ q) := by
    rw [← (K).assoc hz hh P.2.1, ← (K).assoc hu hh P.2.1, e1]
  obtain ⟨xA, vA, hxA, hvA, cA⟩ := pA _ hA ((extrems b f2 hA).mpr eA)
  obtain ⟨xB, vB, hxB, hvB, cB⟩ := pB _ hB ((extrems b f2 hB).mpr eB)
  obtain ⟨t, _, ut⟩ := f3 n.J f2.2.1
  have evA : vA = t := ut vA hvA
  have evB : vB = t := ut vB hvB
  subst evA
  obtain ⟨x, hx, xp, xq⟩ := pair (K) P f2.1 hxA hxB
  refine ⟨x, vA, hx, hvA, ((K).graf hvA hx).mpr ?_⟩
  apply joint (K) P f2.2.1 ((K).tancat hvA hx) hh
  · rw [(K).assoc hvA hx P.1, xp, ((K).graf hvA hxA).mp cA]
  · rw [(K).assoc hvA hx P.2.1, xq, ← evB, ((K).graf hvB hxB).mp cB]


/-- `Fi` és tancada per equalitzadors. -/
theorem fiEq (f3 : F3 N n) {Eq i A B f g : V} (hi : H N i Eq A) (hf : H N f A B)
    (hg : H N g A B) (eq : EqComp N i f i g Eq B)
    (un : ∀ Z x, O N Z → H N x Z A → EqComp N x f x g Z B →
      ∃ w, (H N w Z Eq ∧ N.com w i x) ∧ ∀ v, H N v Z Eq → N.com v i x → v = w)
    (pA : Fi N n A) : Fi N n Eq := by
  have hz := f2.2.2.2.1
  have hu := f2.2.2.2.2.1
  intro h hh e
  have e1 := (extrems b f2 hh).mp e
  have hA := (K).tancat hh hi
  have eA : n.z ⋄ (h ⋄ i) = n.u ⋄ (h ⋄ i) := by
    rw [← (K).assoc hz hh hi, ← (K).assoc hu hh hi, e1]
  obtain ⟨x, v, hx, hv, c⟩ := pA _ hA ((extrems b f2 hA).mpr eA)
  have cx := ((K).graf hv hx).mp c
  obtain ⟨t, _, ut⟩ := f3 n.I f2.1
  have zv : n.z ⋄ v = n.I := (ut _ ((K).tancat hz hv)).trans (ut n.I f2.1).symm
  have hy := (K).tancat hz hh
  have xy : (n.z ⋄ h) ⋄ i = x := by
    rw [(K).assoc hz hh hi, ← cx, ← (K).assoc hz hv hx, zv, (K).esq hx]
  have ii := (eqCompMul (K) hi hf hi hg).mp eq
  have eqh : EqComp N (h ⋄ i) f (h ⋄ i) g n.J B :=
    (eqCompMul (K) hA hf hA hg).mpr (by rw [(K).assoc hh hi hf, (K).assoc hh hi hg, ii])
  obtain ⟨w, _, uw⟩ := un n.J (h ⋄ i) f2.2.1 hA eqh
  have h1 : h = w := uw h hh (((K).graf hh hi).mpr rfl)
  have hvy := (K).tancat hv hy
  have h2 : v ⋄ (n.z ⋄ h) = w :=
    uw _ hvy (((K).graf hvy hi).mpr (by rw [(K).assoc hv hy hi, xy, cx]))
  exact ⟨n.z ⋄ h, v, hy, hv, ((K).graf hv hy).mpr (h2.trans h1.symm)⟩

/-- 𝟙 és el coigualador dels dos extrems de 𝟚 respecte dels objectes que compleixen `Fi`. -/
theorem coigFi (f3 : F3 N n) :
    ∃ t, H N t n.J n.I ∧ EqComp N n.z t n.u t n.I n.I ∧
      ∀ X h, O N X → Fi N n X → H N h n.J X → EqComp N n.z h n.u h n.I X →
        ∃ x, (H N x n.I X ∧ N.com t x h) ∧ ∀ x', H N x' n.I X → N.com t x' h → x' = x := by
  have hz := f2.2.2.2.1
  have hu := f2.2.2.2.2.1
  obtain ⟨t, ht, ut⟩ := f3 n.J f2.2.1
  obtain ⟨i, _, ui⟩ := f3 n.I f2.1
  have zt : n.z ⋄ t = n.I := (ui _ ((K).tancat hz ht)).trans (ui n.I f2.1).symm
  have ut' : n.u ⋄ t = n.I := (ui _ ((K).tancat hu ht)).trans (ui n.I f2.1).symm
  refine ⟨t, ht, (eqCompMul (K) hz ht hu ht).mpr (zt.trans ut'.symm), ?_⟩
  intro X h _ pX hh eq
  have e := (eqCompMul (K) hz hh hu hh).mp eq
  obtain ⟨x, v, hx, hv, c⟩ := pX h hh ((extrems b f2 hh).mpr e)
  have ev : v = t := ut v hv
  subst ev
  refine ⟨x, ⟨hx, c⟩, ?_⟩
  have un : ∀ y, H N y n.I X → N.com v y h → y = n.z ⋄ h := fun y hy cy => by
    rw [← ((K).graf hv hy).mp cy, ← (K).assoc hz hv hy, zt, (K).esq hy]
  exact fun x' hx' c' => (un x' hx' c').trans (un x hx c).symm

end abstracte

/-! ## El fons en una subestructura plena -/

section ple
variable {V : Type} {N : Model V} {σ : Nom → V} {Φ : V → Prop} (b : F1 N σ)
include b

omit b in
/-- F2 es llegeix igual. -/
theorem f2Ple {n : Noms (Ind N Φ)} (f2 : F2 N (nomsV n)) : F2 (ple N Φ) n := f2

/-- F4 es llegeix igual. -/
theorem f4Ple {n : Noms (Ind N Φ)} (f4 : F4 N (nomsV n)) : F4 (ple N Φ) n :=
  ⟨(eqComp_ple b).mpr f4.1, (eqComp_ple b).mpr f4.2.1, (eqComp_ple b).mpr f4.2.2⟩

/-- F5 passa a la subestructura si Φ és tancada per productes. -/
theorem f5Ple (f5 : Suficient.F5 N)
    (cl : ∀ {Q p q A B : V}, Prd N Q p q A B → Φ A → Φ B → Φ Q) :
    Suficient.F5 (ple N Φ) := by
  intro A B oA oB
  obtain ⟨Q, p, q, oQ, P⟩ := f5 A.1 B.1 oA oB
  have pQ := cl P (phiO b A oA) (phiO b B oB)
  let Q' : Ind N Φ := ⟨Q, Q, Q, oQ, pQ, pQ⟩
  exact ⟨Q', ⟨p, Ple.puja b (A := Q') (B := A) P.1⟩, ⟨q, Ple.puja b (A := Q') (B := B) P.2.1⟩, oQ,
    prd_ple b P⟩

/-- F6 passa a la subestructura si Φ és tancada per equalitzadors. -/
theorem f6Ple (f6 : Suficient.F6 N)
    (cl : ∀ {Eq i A B f g : V}, H N i Eq A → H N f A B → H N g A B →
      EqComp N i f i g Eq B →
      (∀ Z x, O N Z → H N x Z A → EqComp N x f x g Z B →
        ∃ w, (H N w Z Eq ∧ N.com w i x) ∧ ∀ v, H N v Z Eq → N.com v i x → v = w) →
      Φ A → Φ Eq) :
    Suficient.F6 (ple N Φ) := by
  intro A B f g oA oB hf hg
  obtain ⟨Eq, i, oE, hi, eq, un⟩ := f6 A.1 B.1 f.1 g.1 oA oB hf hg
  have pE := cl hi hf hg eq un (phiO b A oA)
  let E' : Ind N Φ := ⟨Eq, Eq, Eq, oE, pE, pE⟩
  refine ⟨E', ⟨i, Ple.puja b (A := E') (B := A) hi⟩, oE, hi, (eqComp_ple b).mpr eq, ?_⟩
  intro Z x oZ hx ex
  obtain ⟨w, ⟨hw, cw⟩, uw⟩ := un Z.1 x.1 oZ hx ((eqComp_ple b).mp ex)
  exact ⟨⟨w, Ple.puja b (A := Z) (B := E') hw⟩, ⟨hw, cw⟩,
    fun v hv cv => Subtype.ext (uw v.1 hv cv)⟩

end ple

/-! ## A Cat(𝒮) -/

section cat
variable {U : Type} {M : Model U} {ρ : Nom → U} (Ex : Extensiva M ρ)
local notation "L" => (lleis Ex.s1).lleis
local notation "Nc" => cat M
local notation "bN" => f1Cat Ex.s1 (fun _ => un Ex)

/-- La condició dels extrems d'un functor h : 𝟚 → X, sobre la component d'objectes. -/
theorem extremsCat {X h : Ftr M} (hh : H Nc h (dos Ex) X) :
    (∀ w, (Nc).com (zero Ex) h w → (Nc).com (u Ex) h w) ↔
      (L).mul (Ex.inj 2 0) h.x = (L).mul (Ex.inj 2 1) h.x := by
  have cX := catS Ex.s1 X.cs
  have hm := hmAB Ex.s1 hh
  have hx : H M h.x (Ex.cop 2) X.s.o := hm.hx
  have hy : H M h.y (Ex.cop 3) X.s.r := hm.hy
  have he : (L).mul (tab Ex e2) h.y = (L).mul h.x X.s.e := hm.e
  have e0 : (zero Ex).t = h.s := hh.1.1
  have e1 : (u Ex).t = h.s := hh.1.1
  constructor
  · intro e
    have c := e _ ((com_iff Ex.s1).mpr ⟨e0, rfl⟩)
    exact (com_xy Ex.s1 c).1
  · intro e w c
    obtain ⟨_, rfl⟩ := (com_iff Ex.s1).mp c
    refine (com_iff Ex.s1).mpr ⟨e1, Ftr.ext rfl rfl e ?_⟩
    show (L).mul (Ex.inj 3 0) h.y = (L).mul (Ex.inj 3 1) h.y
    rw [← inj_tab_mul Ex e2 0 0 (by decide) hy, ← inj_tab_mul Ex e2 1 1 (by decide) hy, he,
      ← (L).assoc (hinj Ex 2 0) hx cX.e, ← (L).assoc (hinj Ex 2 1) hx cX.e, e]

/-- Els extrems de la fletxa que tria h : 𝟚 → X. -/
theorem triaExtrems {X h : Ftr M} (hh : H Nc h (dos Ex) X) :
    (L).mul ((L).mul (Ex.inj 3 2) h.y) X.s.d = (L).mul (Ex.inj 2 0) h.x ∧
    (L).mul ((L).mul (Ex.inj 3 2) h.y) X.s.b = (L).mul (Ex.inj 2 1) h.x := by
  have cX := catS Ex.s1 X.cs
  have hm := hmAB Ex.s1 hh
  have hx : H M h.x (Ex.cop 2) X.s.o := hm.hx
  have hy : H M h.y (Ex.cop 3) X.s.r := hm.hy
  have hd : (L).mul h.y X.s.d = (L).mul (tab Ex d2) h.x := hm.d
  have hb : (L).mul h.y X.s.b = (L).mul (tab Ex b2) h.x := hm.b
  constructor
  · rw [(L).assoc (hinj Ex 3 2) hy cX.d, hd, inj_tab_mul Ex d2 2 0 (by decide) hx]
  · rw [(L).assoc (hinj Ex 3 2) hy cX.b, hb, inj_tab_mul Ex b2 2 1 (by decide) hx]

/-- **Lectura de `Fi` a Cat(𝒮).** X compleix `Fi` si i només si tot punt de R_X amb els dos
    extrems iguals és una identitat. Sense (S4). -/
theorem fi_iff {X : Ftr M} (oX : O Nc X) :
    Fi Nc (noms Ex) X ↔
      ∀ f, H M f Ex.T X.s.r → (L).mul f X.s.d = (L).mul f X.s.b →
        (L).mul ((L).mul f X.s.d) X.s.e = f := by
  have cX := catS Ex.s1 X.cs
  have oR := orr Ex.s1 X.cs
  have oT := Ex.terminal.1
  constructor
  · intro pX f hf e
    obtain ⟨h, ⟨hh, eh⟩, _⟩ := homDos Ex oX hf
    obtain ⟨fd, fb⟩ := triaExtrems Ex hh
    rw [eh] at fd fb
    obtain ⟨x, v, hx, hv, c⟩ := pX h hh ((extremsCat Ex hh).mpr (fd.symm.trans (e.trans fb)))
    have mx := hmAB Ex.s1 hx
    have mv := hmAB Ex.s1 hv
    have hy := (com_xy Ex.s1 c).2
    have vy : H M v.y (Ex.cop 3) Ex.T := mv.hy
    have xy : H M x.y Ex.T X.s.r := mx.hy
    have xx : H M x.x Ex.T X.s.o := mx.hx
    have e1 : (L).mul Ex.T x.y = (L).mul x.x X.s.e := mx.e
    have f1 : f = (L).mul x.x X.s.e := by
      rw [← eh, hy, ← (L).assoc (hinj Ex 3 2) vy xy,
        tu Ex ((L).tancat (hinj Ex 3 2) vy) oT, e1]
    rw [f1, ed L cX xx]
  · intro deg h hh e
    have hy' : H M h.y (Ex.cop 3) X.s.r := (hmAB Ex.s1 hh).hy
    obtain ⟨fd, fb⟩ := triaExtrems Ex hh
    obtain ⟨f, hfe⟩ : ∃ f, f = (L).mul (Ex.inj 3 2) h.y := ⟨_, rfl⟩
    rw [← hfe] at fd fb
    have hf : H M f Ex.T X.s.r := hfe ▸ (L).tancat (hinj Ex 3 2) hy'
    have dg := deg f hf (fd.trans (((extremsCat Ex hh).mp e).trans fb.symm))
    have ha : H M ((L).mul f X.s.d) Ex.T X.s.o := (L).tancat hf cX.d
    have hae := (L).tancat ha cX.e
    obtain ⟨_, ht, hx, hy⟩ := oX.1
    obtain ⟨v, hv, _⟩ := (f3Const Ex) (dos Ex) (O_idt Ex.s1 _ _)
    have hv : H (cat M) v (dos Ex) (un Ex) := hv
    have vy : H M v.y (Ex.cop 3) Ex.T := (hmAB Ex.s1 hv).hy
    have e0 : v.t = discS Ex.T := hv.2.1.symm
    let xF : Ftr M := ⟨discS Ex.T, X.s, (L).mul f X.s.d, (L).mul ((L).mul f X.s.d) X.s.e,
      discP Ex.s1 oT, X.cs, (homM_iff L (catDisc L oT) cX).mpr (homPunt L cX oR oT ha)⟩
    have hxF : H (cat M) xF (un Ex) X := ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ht, hx, hy⟩⟩
    have hc : H (cat M) (compF Ex.s1 v xF e0) (dos Ex) X := ⟨hv.1, ⟨rfl, ht, hx, hy⟩⟩
    have pt : (L).mul (Ex.inj 3 2) (compF Ex.s1 v xF e0).y = f := by
      show (L).mul (Ex.inj 3 2) ((L).mul v.y ((L).mul ((L).mul f X.s.d) X.s.e)) = f
      rw [← (L).assoc (hinj Ex 3 2) vy hae, tu Ex ((L).tancat (hinj Ex 3 2) vy) oT,
        (L).esq hae]
      exact dg
    obtain ⟨h0, _, un⟩ := homDos Ex oX hf
    have eq : h = compF Ex.s1 v xF e0 := (un h hh hfe.symm).trans (un _ hc pt).symm
    exact ⟨xF, v, hxF, hv, (com_iff Ex.s1).mpr ⟨e0, eq⟩⟩

/-- Les categories internes primes compleixen `Fi`: en un preordre, tot endomorfisme és
    una identitat. -/
theorem fiPrima {X : Ftr M} (oX : O Nc X) (pX : Prima Ex X) : Fi Nc (noms Ex) X := by
  have cX := catS Ex.s1 X.cs
  apply (fi_iff Ex oX).mpr
  intro f hf e
  have ha := (L).tancat hf cX.d
  apply pX Ex.T _ _ ((L).tancat ha cX.e) hf
  · rw [ed L cX ha]
  · rw [eb L cX ha, e]

/-! ## El monoide {1, e}, amb e·e = e: (T, 2·T, 4·T)

   Les taules d, e, l i m són les del grup de dos elements de `CatStaules`. Només canvia la
   composició: (1,1) ↦ 1, (1,e) ↦ e, (e,1) ↦ e, (e,e) ↦ e. -/

def cI : Fin 4 → Fin 2 := tb 1 [0, 1, 1, 1]

noncomputable def iS : S U := tupla Ex dZ dZ eZ lZ mZ cI

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem catI : CatS L (iS Ex) :=
  catTuplaG Ex dZ dZ eZ lZ mZ cI (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- El monoide {1, e}, com a objecte de Cat(𝒮). -/
noncomputable def iOb : Ftr M := idt Ex.s1 (iS Ex) (catP Ex.s1 (catI Ex))

/-- Si T no és inicial, el monoide {1, e} no compleix `Fi`: e és un endomorfisme que no és
    la identitat. -/
theorem noFiI (hT : ¬ Inicial M Ex.T) : ¬ Fi Nc (noms Ex) (iOb Ex) := by
  intro p
  have h := (fi_iff Ex (O_idt Ex.s1 _ _)).mp p (Ex.inj 2 1) (hinj Ex 2 1) rfl
  have h' : (L).mul ((L).mul (Ex.inj 2 1) (tab Ex dZ)) (tab Ex eZ) = Ex.inj 2 1 := h
  rw [tab_inj, tab_inj] at h'
  have eq : Ex.inj 2 0 = Ex.inj 2 1 := h'
  have oT : H M Ex.T Ex.T Ex.T := Ex.terminal.1
  exact hT (disjCop Ex (Ex.copot 2) (by decide : (0 : Fin 2) ≠ 1) oT oT (by rw [eq]))

/-! ## La subestructura FinSub(𝒮) -/

/-- Els individus de FinSub(𝒮). -/
abbrev IndF : Type := Ind (cat M) (Fi (cat M) (noms Ex))

/-- FinSub(𝒮): la subestructura plena de Cat(𝒮) sobre les categories internes en què tot
    endomorfisme és una identitat. -/
abbrev fsCat : Model (IndF Ex) := ple (cat M) (Fi (cat M) (noms Ex))

theorem fiUn : Fi Nc (noms Ex) (un Ex) := fiDisc (discDsc Ex Ex.terminal.1)
theorem fiDos : Fi Nc (noms Ex) (dos Ex) := fiPrima Ex (O_idt Ex.s1 _ _) (primT Ex T2)
theorem fiTres : Fi Nc (noms Ex) (tres Ex) := fiPrima Ex (O_idt Ex.s1 _ _) (primT Ex T3)

/-- Les vuit constants, a FinSub(𝒮). -/
noncomputable def nomsF : Noms (IndF Ex) :=
  ⟨Onze.mk (un Ex) (f2Cat Ex).1 (fiUn Ex) (fiUn Ex),
    Onze.mk (dos Ex) (f2Cat Ex).2.1 (fiDos Ex) (fiDos Ex),
    Onze.mk (tres Ex) (f2Cat Ex).2.2.1 (fiTres Ex) (fiTres Ex),
    Onze.mk (zero Ex) (f2Cat Ex).2.2.2.1 (fiUn Ex) (fiDos Ex),
    Onze.mk (u Ex) (f2Cat Ex).2.2.2.2.1 (fiUn Ex) (fiDos Ex),
    Onze.mk (alfa Ex) (f2Cat Ex).2.2.2.2.2.1 (fiDos Ex) (fiTres Ex),
    Onze.mk (beta Ex) (f2Cat Ex).2.2.2.2.2.2.1 (fiDos Ex) (fiTres Ex),
    Onze.mk (gamma Ex) (f2Cat Ex).2.2.2.2.2.2.2 (fiDos Ex) (fiTres Ex)⟩

theorem nomsF_val : nomsV (nomsF Ex) = noms Ex := rfl

/-- `Fi` conté les discretes i els seus productes amb 𝟚 i amb 𝟛. -/
theorem tancaF (sep : SeparaCat Ex) : Tanca Nc (Fi Nc (noms Ex)) (nomsF Ex) where
  f2 := f2Cat Ex
  disc := fun _ _ d => fiDisc d
  prodJ := fun _ _ _ _ _ d P => fiPrd bN (f2Cat Ex) (f3Const Ex) P (fiDisc d) (fiDos Ex)
  prodK := fun _ _ _ _ _ d P => fiPrd bN (f2Cat Ex) (f3Const Ex) P (fiDisc d) (fiTres Ex)
  exJ := Unic.pdCat Ex sep
  exK := pkCat Ex sep

/-- **La part que no depèn dels blocs de les discretes.** Si T no és inicial, FinSub(𝒮)
    compleix F1, F2, F3, F4, (O), (E1)′ i (E2)′, i hi falla (E3)′. L'esbós que no es
    realitza és el del monoide {1, e}. -/
theorem finSubBase (sep : SeparaCat Ex) (hT : ¬ Inicial M Ex.T) (τ : Nom → IndF Ex) :
    F1 (fsCat Ex) τ ∧ F2 (fsCat Ex) (nomsF Ex) ∧ F3 (fsCat Ex) (nomsF Ex) ∧
    F4 (fsCat Ex) (nomsF Ex) ∧ (nomsF Ex).z ≠ (nomsF Ex).u ∧
    E1G (fsCat Ex) (nomsF Ex) ∧ E2G (fsCat Ex) (nomsF Ex) ∧ ¬ E3G (fsCat Ex) (nomsF Ex) := by
  have T := tancaF Ex sep
  have e1 := Sis.e1Cat Ex sep
  have e2 := Vuit.e2Cat Ex sep
  refine ⟨f1Ple bN τ, f2Ple (n := nomsF Ex) (f2Cat Ex), f3Ple bN (n := nomsF Ex) (f3Const Ex),
    f4Ple bN (n := nomsF Ex) (f4Cat Ex), ?_, e1Ple bN T e1, e2Ple bN T (f3Const Ex) e1 e2,
    noE3Ple bN T (f3Const Ex) e1 e2 (O_idt Ex.s1 (iS Ex) (catP Ex.s1 (catI Ex))) ?_⟩
  · intro e
    have e' : zero Ex = u Ex := congrArg Subtype.val e
    have ex : Ex.inj 2 0 = Ex.inj 2 1 := congrArg Ftr.x e'
    have oT : H M Ex.T Ex.T Ex.T := Ex.terminal.1
    exact hT (disjCop Ex (Ex.copot 2) (by decide : (0 : Fin 2) ≠ 1) oT oT (by rw [ex]))
  · intro A _ pA iso
    exact noFiI Ex hT (fiIso bN (f2Cat Ex) iso pA)

/-- Un bloc de les discretes val a FinSub(𝒮) si i només si val a Cat(𝒮). -/
theorem blocF (sep : SeparaCat Ex) (τ : Nom → IndF Ex) {p : Formula} (hp : Tipada buit p)
    (σ' : Nom → Ftr M) :
    satisfaccio (discModel (fsCat Ex) (nomsF Ex)) τ p ↔
      satisfaccio (discModel Nc (noms Ex)) σ' p :=
  blocPle bN τ (n := nomsF Ex) (tancaF Ex sep).disc hp σ'

/-- F5 i F6 a FinSub(𝒮), si Cat(𝒮) compleix les nou hipòtesis de `Nou`. -/
theorem f56F {σ' : Nom → Ftr M} (s : Nou Nc σ' (noms Ex)) :
    Suficient.F5 (fsCat Ex) ∧ Suficient.F6 (fsCat Ex) :=
  ⟨f5Ple bN (Suficient.f5 s) (fun P a b' => fiPrd bN (f2Cat Ex) (f3Const Ex) P a b'),
    f6Ple bN (Suficient.f6 s)
      (fun hi hf hg eq un pA => fiEq bN (f2Cat Ex) (f3Const Ex) hi hf hg eq un pA)⟩

/-- **A FinSub(𝒮), el coigualador dels dos extrems de 𝟚 és 𝟙.** És el coigualador de què
    parteix la proposició 7.17 de l'article; aquí no dona els naturals. -/
theorem coigExtremsF :
    ∃ t, Coig (fsCat Ex) (nomsF Ex).I t (nomsF Ex).z (nomsF Ex).u (nomsF Ex).I (nomsF Ex).J := by
  obtain ⟨t, ht, eq, un⟩ := coigFi bN (f2Cat Ex) (f3Const Ex)
  refine ⟨⟨t, Ple.puja bN (A := (nomsF Ex).J) (B := (nomsF Ex).I) ht⟩, ht,
    (eqComp_ple bN).mpr eq, ?_⟩
  intro X h oX hh e
  obtain ⟨x, ⟨hx, c⟩, ux⟩ := un X.1 h.1 oX (phiO bN X oX) hh ((eqComp_ple bN).mp e)
  exact ⟨⟨x, Ple.puja bN (A := (nomsF Ex).I) (B := X) hx⟩, ⟨hx, c⟩,
    fun x' hx' c' => Subtype.ext (ux x'.1 hx' c')⟩

end cat

/-! ## Els conjunts finits -/

/-- **FinSub.** La subestructura plena de Cat(conjunts finits) sobre les categories en què
    tot endomorfisme és una identitat compleix F1–F6, (O), (E1)′, (E2)′ i els blocs
    (P), (D), (AC) i (SR) de les discretes. Hi fallen (E3)′ i (N).

    No hi ha els exponencials (X) ni els colímits finits (CF) de la definició 7.11 de
    l'article: continuen amb prova manual. -/
theorem finSub :
    ∃ τ : Nom → IndF extFinits,
      F1 (fsCat extFinits) τ ∧ F2 (fsCat extFinits) (nomsF extFinits) ∧
      F3 (fsCat extFinits) (nomsF extFinits) ∧ F4 (fsCat extFinits) (nomsF extFinits) ∧
      Suficient.F5 (fsCat extFinits) ∧ Suficient.F6 (fsCat extFinits) ∧
      (nomsF extFinits).z ≠ (nomsF extFinits).u ∧
      E1G (fsCat extFinits) (nomsF extFinits) ∧ E2G (fsCat extFinits) (nomsF extFinits) ∧
      ¬ E3G (fsCat extFinits) (nomsF extFinits) ∧
      satisfaccio (discModel (fsCat extFinits) (nomsF extFinits)) τ A8pm ∧
      satisfaccio (discModel (fsCat extFinits) (nomsF extFinits)) τ A10 ∧
      ¬ satisfaccio (discModel (fsCat extFinits) (nomsF extFinits)) τ A11 ∧
      satisfaccio (discModel (fsCat extFinits) (nomsF extFinits)) τ A12 ∧
      ∀ π τ' φ (ad : Admissible π τ' φ),
        satisfaccio (discModel (fsCat extFinits) (nomsF extFinits)) τ (directa π τ' φ ad) := by
  have sep := separaCat extFinits (separaConj midaFinita)
  have h10 := Model.a10Conj midaFinita valFinits
  have hT := (a10Iff extFinits).mp h10
  let τ : Nom → IndF extFinits := fun _ => (nomsF extFinits).I
  let σ' : Nom → Ftr (conj finita) := fun _ => un extFinits
  have bl := fun {p : Formula} (hp : Tipada buit p) =>
    (blocF extFinits sep τ hp σ').trans (Model.bloc extFinits sep valFinits σ' hp)
  have s : Nou (cat (conj finita)) σ' (noms extFinits) :=
    ⟨f1Cat extFinits.s1 σ', f3Const extFinits,
      (Model.bloc extFinits sep valFinits σ' tipadaA8pm).mpr (a8Fin valFinits),
      Sis.e1Cat extFinits sep, Vuit.e2Cat extFinits sep, Vuit.e3Cat extFinits sep⟩
  obtain ⟨f1, f2, f3, f4, o, e1, e2, ne3⟩ := finSubBase extFinits sep hT τ
  obtain ⟨f5, f6⟩ := f56F extFinits s
  exact ⟨τ, f1, f2, f3, f4, f5, f6, o, e1, e2, ne3, (bl tipadaA8pm).mpr (a8Fin valFinits),
    (bl tipadaA10).mpr h10, fun h => noA11Fin valFinits ((bl tipadaA11).mp h),
    (bl tipadaA12).mpr (a12 midaFinita valFinits),
    fun π τ' φ ad => (bl (directaTipada π τ' φ ad)).mpr (srFinits valFinits π τ' φ ad)⟩

end Fonaments.CatS.FinSub
#print axioms Fonaments.CatS.FinSub.fiPrd
#print axioms Fonaments.CatS.FinSub.fiEq
#print axioms Fonaments.CatS.FinSub.fi_iff
#print axioms Fonaments.CatS.FinSub.catI
#print axioms Fonaments.CatS.FinSub.finSubBase
#print axioms Fonaments.CatS.FinSub.coigExtremsF
#print axioms Fonaments.CatS.FinSub.finSub
