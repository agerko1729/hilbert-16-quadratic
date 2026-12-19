import PorticoSpark261
import PorticoStrength261
import QuayKnots261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles Confinement
variable {P V:Plane→Plane} {R a b:ℝ} {S:Set Space} {d:Coeff}
def Lower (g:Coeff) (x:ℝ):=HasRay (field g) 0 x ∧ ret g x=x ∧ deriv (Confinement.delta (field g) 0) x≤0
namespace Wall
variable (h:Wall f g K P R)
include h
theorem lower (hg:(0:Plane)∈(field g).good) (hy:0<y) (ht:y<ret g y)
    (hs:∀t∈Icc y (ret g y),peg t∈hold P R K):∃x≥y,peg x∈hold P R K ∧ Lower g x:=by
  have hm:Continuous peg:=by unfold peg Wheel.Wash.peg;fun_prop
  let J: Set ℝ:={b|y≤b ∧ ∀t∈Icc y b,peg t∈hold P R K}
  have hret:ret g y∈J:=⟨ht.le,hs⟩
  have hc:IsClosed J:=by
    apply isClosed_iff_frequently.mpr
    intro x hx
    have hh:=isClosed_Ici.mem_of_frequently_of_tendsto (hx.mono fun _ h=>h.1) tendsto_id
    refine ⟨hh,fun t ha=>?_⟩
    have hu:Continuous (fun x=>peg (min t x)):=hm.comp (continuous_const.min continuous_id)
    rw [←min_eq_left ha.2]
    exact h.compact.isClosed.mem_of_frequently_of_tendsto (hx.mono fun _ h=>h.2 _ ⟨le_min ha.1 h.1,min_le_right ..⟩) (hu.tendsto x)
  have hj:IsCompact J:=(h.compact.image continuous_fst).of_isClosed_subset hc fun t ht=>⟨_,ht.2 _ ⟨ht.1,le_rfl⟩,rfl⟩
  obtain ⟨r,hr,he⟩:=hj.exists_isGreatest ⟨_,hret⟩
  have hb:y<r:=ht.trans_le (he hret)
  have hP (x:ℝ) (hx:x∈Icc y r):=h.drops hg (hy.trans_le hx.1) (hr.2 x hx)
  have hC:ContinuousOn (ret g) (Icc y r):=fun _ h=>((hP _ h).1.regular hg.1).1.continuousAt.continuousWithinAt
  have hv:ret g r≤r:=by
    by_contra! hn
    apply hn.not_ge
    refine he ⟨(hb.trans hn).le,fun t ht'=>?_⟩
    rcases le_total t r with hh|hh
    · exact hr.2 t ⟨ht'.1,hh⟩
    obtain ⟨u,hu,rfl⟩:=intermediate_value_Icc hb.le hC ⟨(he hret).trans hh,ht'.2⟩
    exact part (hP u hu).2
  obtain ⟨x,hx,he,hd⟩:=FourCycles.One.Stable.find_cross false (f:=Confinement.delta (field g) 0) hb
    (fun _ hi=>((hP _ hi).1.regular hg.1).1.sub analyticAt_id) ⟨(sub_pos.mpr ht).le,sub_nonpos.mpr hv⟩
  exact ⟨x,hx.1,hr.2 _ hx,(hP x hx).1,sub_eq_zero.mp he,hd⟩
end Wall
theorem retained (h:Wall f g K P R) (hp:peg x∈hold P R K) {G:Orbit}
    (hg:(field g).PeriodicOrbit G) (hh:peg x∈G):G⊆hold P R K:=by
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩:=hg
  obtain ⟨t,he⟩:=hh
  rintro v ⟨s,rfl⟩
  obtain ⟨n,hn⟩:=exists_nat_gt ((t-s)/T)
  rw [div_lt_iff₀ hT] at hn
  have hv:t≤s+n*T:=by linarith
  have ha: (field g).ArcODE z t (s+n*T):=fun u _=>hz u
  have hu:=h.traps ha (he.symm ▸ hp) _ (right_mem_Icc.mpr hv)
  rwa [←nsmul_eq_mul,ht.nsmul] at hu
theorem Lower.held (h:Lower g x) (hh:Wall f g K P R) (hg:vel g 0=0) (hp:peg x∈hold P R K)
    (hs:∀p∈hold P R K,Chambers.Lift.up p∈S):Limit.AffineLocal.Stays g S (peg x):=by
  have he: (field g).eval 0=0:=(field_eval ..).trans hg
  have hd:=h.2.2
  rw [delta_eq h.1 he,sub_nonpos] at hd
  obtain ⟨I,hi,hr⟩:=h.1.orbit he h.2.1
  have ho:peg x∈I:=by
    rw [←Wall.peg_eq];exact (hi.symm.subset (mem_singleton _)).1
  obtain ⟨w,T,hw,hK⟩:=Chambers.Lift.of_periodic hr.periodic
  obtain ⟨t,ht⟩:=hK.symm.subset (mem_image_of_mem Chambers.Lift.up ho)
  refine ⟨fun s=>w (s+t),T,hw.shift t,by simpa using ht,fun s=>?_,?_⟩
  · obtain ⟨q,hq,he'⟩:=hK.subset (mem_range_self (s+t))
    change w (s+t)∈S;rw [←he'];exact hs _ (retained hh hp hr.periodic ho hq)
  have heq:range (affine ∘ fun s=>w (s+t))=I:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hw.shift t) (heq.symm ▸ hr)]
  exact hd
end Chambers.Portico
