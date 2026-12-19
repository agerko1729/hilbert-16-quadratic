import PorticoTrap261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles Confinement
variable {P:Plane→Plane} {R a b:ℝ}
abbrev peg:=Wheel.Wash.peg
def ret (g:Coeff):=rayReturn (field g) 0
def Fall (g:Coeff):=∃x,HasRay (field g) 0 x ∧ ret g x=x ∧ deriv (Confinement.delta (field g) 0) x≤0
namespace Wall
variable (h:Wall f g K P R)
include h
theorem up (ha:peg x∈hold P R K) (hx:0<x):0<((field g).eval (peg x)).2:=by
  have hh:=h.spin _ ha (by intro he;have hu:=congrArg Prod.fst he;exact hx.ne' hu)
  rw [field_eval]
  unfold Wheel.spin Affine.wedge at hh
  change 0<x*(vel g (peg x)).2-0*_ at hh
  rw [zero_mul,sub_zero] at hh
  exact pos_of_mul_pos_right hh hx.le
omit h in
lemma peg_eq (x:ℝ):launch 0 x=peg x:=by simp [launch,peg,Wheel.Wash.peg]
theorem drops (hg:(0:Plane)∈(field g).good) (hx:0<x) (ha:peg x∈hold P R K):
    HasRay (field g) 0 x ∧ peg (ret g x)∈core P R K:=by
  have he:(field g).about 0=field g:=by
    simp [Field.about,offset,Poly.eval,Poly.dx,Poly.dy]
  have hu:(field g).Traps (hold P R K):=h.traps
  have hv:=h.turns
  rw [←he] at hu hv
  obtain ⟨⟨y,v⟩,⟨_,hy,hh⟩,hk⟩:=puncture_hit h.compact hu hg hv ha ⟨hx,rfl⟩
  change v=0 at hh
  subst v
  have hf:=FourCycles.Field.about_hit hk
  have hr:=rayReturn_eq hy hf
  have hw:peg y∈core P R K:=by
    rw [he] at hk
    obtain ⟨T,hT,z,ha',hb,hz,_⟩:=hk
    change (y,0)∈core P R K
    rw [←hb];exact h.enters hz (ha'.symm ▸ ha) hT
  refine ⟨⟨hx,hr.symm ▸ hy,?_,?_,by rw [hr];exact hf⟩,?_⟩
  · rw [peg_eq];exact (h.up ha hx).ne'
  · rw [hr,peg_eq];exact (h.up (part hw) hy).ne'
  rw [ret,hr];exact hw
theorem fall (hg:(0:Plane)∈(field g).good) (hy:0<y) (ht:y<ret g y)
    (hs:∀t∈Icc y (ret g y),peg t∈hold P R K):Fall g:=by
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
  exact ⟨x,(hP x hx).1,sub_eq_zero.mp he,hd⟩
end Wall
end Chambers.Portico
