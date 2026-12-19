import PorticoFilmCross261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {P:Plane→Plane} {R a b:ℝ} {z:ℝ→Plane}
structure Film (f g:Coeff) (K:Set Plane) (P:Plane→Plane) (R:ℝ):Prop where
  guard:Guard f K
  knots:(zeros f).Finite
  smooth:∀p∈Metric.closedBall (0:Plane) R,DifferentiableAt ℝ P p
  clear:∀p∈hold P R K,p∈Metric.ball 0 R
  push:∀p∈hold P R K,P p∈rim K→Tilt f K (P p) (fderiv ℝ P p (vel g p))
  spin:∀p∈hold P R K,p≠0→0<Wheel.spin g p
namespace Film
variable (h:Film f g K P R)
include h
theorem compact:IsCompact (hold P R K):=(isCompact_closedBall (0:Plane) R).of_isClosed_subset
  ((show ContinuousOn P (Metric.closedBall (0:Plane) R) from fun p hp=>(h.smooth _ hp).continuousAt.continuousWithinAt).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall isClosed_closure) inter_subset_left
theorem inside:IsOpen (core P R K):=by
  refine isOpen_iff_mem_nhds.mpr fun p hp=>?_
  exact inter_mem (Metric.isOpen_ball.mem_nhds hp.1)
    ((h.smooth _ (Metric.ball_subset_closedBall hp.1)).continuousAt.preimage_mem_nhds ((inner_open h.guard.finiteSize.isClosed).mem_nhds hp.2))
omit h in
theorem part:core P R K⊆hold P R K:=fun _ hp=>⟨Metric.ball_subset_closedBall hp.1,subset_closure hp.2⟩
theorem crossing (ha:z t∈hold P R K) (hn:z t∉core P R K) (hd:HasDerivAt z ((field g).eval (z t)) t):
    (∀ᶠs in 𝓝[<] t,z s∉core P R K) ∧ (∀ᶠs in 𝓝[>] t,z s∈core P R K):=by
  rw [field_eval] at hd
  have hu:=h.clear _ ha
  have he: P (z t)∈rim K:=(h.guard.closure_cases ha.2).resolve_left fun ht=>hn ⟨hu,ht⟩
  have hp:=((h.smooth _ ha.1).hasFDerivAt.comp_hasDerivAt t hd)
  obtain ⟨hs,hp⟩:=Portico.crossing (z:=P ∘ z) h.guard h.knots he hp (h.push _ ha he)
  exact ⟨hs.mono fun _ h he=>h he.2,
    ((hd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hu)).filter_mono nhdsWithin_le_nhds).and hp⟩
theorem stays (hz:(field g).ArcODE z a b) (ha:z a∈core P R K) (hab:a≤b):z b∈core P R K:=by
  by_contra hn
  let J:=Icc a b∩z ⁻¹' (core P R K)ᶜ
  have hc:ContinuousOn z (Icc a b):=fun t ht=>(hz t ht).continuousAt.continuousWithinAt
  have hk:IsCompact J:=isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc h.inside.isClosed_compl) inter_subset_left
  obtain ⟨r,⟨hr,hr'⟩,hm⟩:=hk.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hn⟩
  have ht:=hr.1.lt_of_ne (fun he=>hr' (he ▸ ha))
  have hu:∀ᶠu in 𝓝[<] r,z u∈core P R K:=by
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu
    by_contra! hh
    exact hu.2.not_ge (hm ⟨⟨hu.1.le,hu.2.le.trans hr.2⟩,hh⟩)
  have hd:=hz r hr
  have hv:=h.compact.isClosed.mem_of_tendsto (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hu.mono fun _ h=>part h)
  obtain ⟨_,ha,hb⟩:=(hu.and (h.crossing hv hr' hd).1).exists
  exact hb ha
theorem enters (hz:(field g).ArcODE z a b) (ha:z a∈hold P R K) (hab:a<b):z b∈core P R K:=by
  by_cases hn:z a∈core P R K
  · exact h.stays hz hn hab.le
  obtain ⟨t,ht,hm⟩:=(((h.crossing ha hn (hz a ⟨le_rfl,hab.le⟩)).2).and (Ioo_mem_nhdsGT hab)).exists
  exact h.stays (fun _ hu=>hz _ ⟨hm.1.le.trans hu.1,hu.2⟩) ht hm.2.le
theorem traps:(field g).Traps (hold P R K):=by
  intro z a b hz ha t ht
  rcases ht.1.eq_or_lt with rfl|hh
  · exact ha
  exact part (h.enters (fun _ hu=>hz _ ⟨hu.1,hu.2.trans ht.2⟩) ha hh)
theorem turns:FourCycles.Rotation.Turns (field g) (hold P R K \ {0}):=by
  intro p hp;rw [field_eval];exact (h.spin _ hp.1 hp.2).ne'
end Film
open FourCycles Confinement
namespace Film
variable (h:Film f g K P R)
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
end Film
end Chambers.Portico
