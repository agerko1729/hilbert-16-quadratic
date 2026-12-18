import SecNodeTurn261
import SecCone261

/-! Positive first sign with positive saddle trace
excludes every later crossing. The exclusion beyond a
fixed positive angle persists at accumulation points. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Chambers.Affine Node.Elliptic Wheel

namespace Route
variable {L : Route} {s t : ℝ}

theorem before (hk : t∈L.seen) (hs : 0<s) (ht : s<t) : s∈L.seen := by
  obtain ⟨x,K,h⟩ := hk
  have hi : s∈L.interval := ⟨hs,ht.trans h.ht.2⟩
  have hr := L.sole _ hi
  obtain ⟨G,hG,_⟩ := (L.turn _ hi _ h.ht ht).orbit h.guard h.regular
    (L.rotor _ hi) (L.trace _ hi) hr.2.1 (Zeros.finite (leading_of_good_infinity (L.good _ hi)) hr.simple)
  obtain ⟨r,hh⟩ := L.crossing hi hG
  exact ⟨r,G,hh⟩

theorem bound (hs : 0<s) (hk : s∉L.seen) : closure L.seen ⊆ Iic s :=
  closure_minimal (fun _ ht => le_of_not_gt fun h => hk (before ht hs h)) isClosed_Iic

theorem missing {J : Route} (hb : Turns (L.F t) (J.F s)) (hs : s∈J.interval)
    (hh : ∀ K, ¬(field (J.F s)).PeriodicOrbit K) : t∉L.seen := by
  rintro ⟨x,K,hK⟩
  obtain ⟨G,hG,_⟩ := hb.orbit hK.guard hK.regular (J.rotor _ hs) (J.trace _ hs)
    (J.sole _ hs).2.1 (Zeros.finite (leading_of_good_infinity (J.good _ hs)) (J.sole _ hs).simple)
  exact hh _ hG

end Route

namespace Base
variable {P : Base} {t s : ℝ}

def repel : Set Base := {P | P.Valid ∧ 0<P.d ∧ 0<P.first}

theorem Valid.vacant (w : P.Valid) (hd : 0<P.d) (hf : 0<P.first) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ K, ¬(field (P.F t)).PeriodicOrbit K := by
  let f := SecWeak.S P.a P.v P.h P.d
  have hg := w.2
  have hh : delta f<0 := SecWeak.angular w.1 P.r P.v
  have hv : Hopf.first f 0<0 := by
    rw [show f=SecWeak.S P.a P.v P.h P.d from rfl,SecWeak.first]
    exact neg_neg_of_pos ((SecWeak.measure ..).symm ▸ hf)
  have he := (hg.weak hh).matched hv (hg.falls hd)
  have hclean := he.near (Hopf.cubic he.zero he.trace he.positive hv.ne)
  let G := fun t => (-1:ℝ) • reflect (P.F t)
  have h₀ : G 0=f := by
    simp only [G,P.begin]
    ext i;fin_cases i <;> simp [W,SecWeak.S,reflect,f]; ring
  have hc : Continuous G := by
    have hc : Continuous (fun t => reflect (P.F t)) := reflect_cont.comp w.path.cont
    unfold G
    fun_prop
  have ht : Tendsto (fun t => (G t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (f,0)) := by
    rw [←h₀]
    exact ((hc.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT P.length,ht.eventually hclean] with t ht hh K hK
  have htr : tr (G t) 0<0 := by
    rw [show G t=(-1:ℝ) • reflect (P.F t) from rfl,smul_tr,neg_one_mul,←flipY_zero,reflect_tr]
    exact neg_neg_of_pos (w.path.trace t ht)
  have hz : vel (G t) 0=0 := by
    rw [vel,show G t=(-1:ℝ) • reflect (P.F t) from rfl,smul_hom,←flipY_zero,reflect_hom,
      ←vel,(w.sole _).1,flipY_zero,smul_zero]
  have hg := (hh hz).1 (mul_pos_of_neg_of_neg htr hv)
  have hk := (clockChange _ (-1) (by norm_num)).periodic ((mirror_push _).conjugacy.periodic hK)
  have hi := Return.orbit_isolated (nonneutral hg.1) hk
  rw [hg.2] at hi
  exact hi

private theorem select_near {X : Type*} [TopologicalSpace X] {m : X} {t : ℝ}
    {K : X → ℝ → Prop} {F : (X × ℝ) → (X × ℝ) → Prop}
    (h : ∀ᶠ q in 𝓝 ((m,t),(m,(0:ℝ))), F q.1 q.2)
    (hv : ∃ᶠ x in 𝓝 m, ∃ᶠ s in 𝓝 (0:ℝ), K x s) :
    ∃ x s, K x s ∧ ∀ᶠ y in 𝓝 m,F (y,t) (x,s) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨W,hW,I,hI,hWI⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨x,hx,hh⟩ := (hv.and_eventually hW).exists
  obtain ⟨s,hs,hi⟩ := (hx.and_eventually hI).exists
  have hu : Tendsto (fun Q : X => (Q,t)) (𝓝 m) (𝓝 (m,t)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨x,s,hs,?_⟩
  filter_upwards [hu.eventually hU] with Q hq
  exact hUV (show ((Q,t),(x,s))∈U ×ˢ V from ⟨hq,hWI ⟨hh,hi⟩⟩)

def Quiet (P : Base) (s : ℝ) :=
  ∃ h : P.Valid,s∈h.path.interval ∧ ∀ K, ¬(field (P.F s)).PeriodicOrbit K

theorem frequent (hp : P∈closure repel) : ∃ᶠ R in 𝓝 P, ∃ᶠ s in 𝓝 (0:ℝ),Quiet R s := by
  apply (mem_closure_iff_frequently.mp hp).mono
  rintro R ⟨w,hd,hf⟩
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ),Quiet R s := by
    filter_upwards [Ioo_mem_nhdsGT R.length,w.vacant hd hf] with s hs hh
    exact ⟨w,hs,hh⟩
  exact hh.frequently.filter_mono nhdsWithin_le_nhds

theorem Valid.wall_bound (w : P.Valid) (ht : 0<t) (hp : P∈closure repel) :
    ∃ R s, Quiet R s ∧ ∀ᶠ Q in 𝓝 P, Turns (Q.F t) (R.F s) :=
  select_near (F:=fun q p : Base × ℝ => Turns (q.1.F q.2) (p.1.F p.2))
    (w.comparison ht) (frequent hp)

theorem Valid.block (w : P.Valid) (ht : 0<t) (hp : P∈closure repel) :
    ∀ᶠ Q in 𝓝 P, ∀ b : Q.Valid, t∉b.path.seen := by
  obtain ⟨R,s,⟨wR,hs,hk⟩,he⟩ := w.wall_bound ht hp
  filter_upwards [he] with Q ht' b
  exact Route.missing (L:=b.path) (J:=wR.path) (t:=t) (s:=s) ht' hs hk

theorem Valid.eligible (w : P.Valid) (hp : w.path.Works) : P∉closure repel := by
  rintro hk
  obtain ⟨t,_,_,_,_,_,_,h,_⟩ := hp
  exact (w.block h.ht.1 hk).self_of_nhds w ⟨_,_,h⟩

end Base
end Chambers.SecPair
