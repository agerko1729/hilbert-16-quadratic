import Tones261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Signs
open Chambers.Affine
abbrev Code := Set Color × Set (Color × Color × Color)
variable {ι : Type} {x : Spot} {f : Coeff} {m : Plane}

def code (x : Spot) : Code :=
  ({q | ∃ u, root x.1 u ∧ tint x u = q},
   {q | ∃ u v w, root x.1 u ∧ root x.1 v ∧ root x.1 w ∧ spins u v w < 0 ∧
       (tint x u,tint x v,tint x w) = q})

def render (T : ι → Color) (P : ι → ι → ι → Prop) : Code :=
  (range T,{q | ∃ i j k, P i j k ∧ (T i,T j,T k) = q})

theorem code_list [Finite ι] {V : ι → Plane} (h : lists x.1 V)
    (hc : (dirs x.1).encard = ENat.card ι) :
    code x = render (fun i => tint x (V i)) (fun i j k => spins (V i) (V j) (V k) < 0) := by
  apply Prod.ext
  · apply Set.ext
    rintro q
    constructor
    · rintro ⟨u,hu,hq⟩
      obtain ⟨i,t,ht,rfl⟩ := covers h hc hu
      exact ⟨i,(tint_scale ht).symm.trans hq⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,h.1 i,rfl⟩
  apply Set.ext
  rintro q
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,ha,hq⟩
    obtain ⟨i,a,h₁,rfl⟩ := covers h hc hu
    obtain ⟨j,b,h₂,rfl⟩ := covers h hc hv
    obtain ⟨k,c,h₃,rfl⟩ := covers h hc hw
    rw [tint_scale h₁,tint_scale h₂,tint_scale h₃] at hq
    exact ⟨i,j,k,(spins_scale h₁ h₂ h₃).mp ha,hq⟩
  rintro ⟨i,j,k,ha,hq⟩
  exact ⟨_,_,_,h.1 i,h.1 j,h.1 k,ha,hq⟩

theorem code_center (ht : 0 < tr f m) : code (center f m,0) = code (f,m) := by
  simp only [code,center_root ht,center_tint ht]

theorem spin_same (v : Plane) : wedge v v = 0 := by unfold wedge; ring

def clean (x : Spot) := ¬badInfinity x.1 ∧ ∀ v, root x.1 v → weight x.1 x.2 v ≠ 0

theorem clean.near (h : clean x) : ∀ᶠ y in 𝓝 x, code y = code x := by
  let I := dirs x.1
  have hi := ((infinity_regular_iff _).mp h.1).2
  haveI : Finite I := (finite_of_encard_eq_coe (count_dirs hi)).to_subtype
  let V : I → Plane := fun i => Limit.rep i
  have hl : lists x.1 V := listed _
  have hc : (dirs x.1).encard = ENat.card I := rfl
  obtain ⟨r,hr,hs,he⟩ := continuation h.1 hl hc
  have ha (i : I) : ∀ᶠ y in 𝓝 x, tint y (r i y.1) = tint x (V i) := by
    have hh : Tendsto (fun y : Spot => (y,r i y.1)) (𝓝 x) (𝓝 (x,V i)) := by
      rw [←hr i]
      exact tendsto_id.prodMk_nhds ((hs i).tendsto.comp (continuous_fst.tendsto x))
    exact hh.eventually (near_tint (Sector.pole_ne h.1 (hl.1 i).1 (hl.1 i).2)
      (h.2 _ (hl.1 i)))
  have hb (i j k : I) : ∀ᶠ g in 𝓝 x.1,
      spins (r i g) (r j g) (r k g) < 0 ↔ spins (V i) (V j) (V k) < 0 := by
    rcases eq_or_ne i j with rfl|a
    · simp [spins,spin_same]
    rcases eq_or_ne j k with rfl|b
    · simp [spins,spin_same]
    rcases eq_or_ne k i with rfl|c
    · simp [spins,spin_same]
    have ht : spins (V i) (V j) (V k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hl.2 i j a) (hl.2 j k b)) (hl.2 k i c)
    have hh : ContinuousAt (fun g => spins (r i g) (r j g) (r k g)) x.1 := by
      unfold spins wedge; fun_prop
    simp only [←hr] at ht ⊢
    exact near_sign hh ht
  have hd := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (hb i j)
  filter_upwards [(continuous_fst.tendsto x).eventually (he.and hd),eventually_all.mpr ha] with y hy ht
  rw [code_list hy.1.1 hy.1.2,code_list hl hc]
  exact congrArg₂ render (funext ht) (funext fun i => funext fun j => funext fun k => propext (hy.2 i j k))

end Chambers.Signs
