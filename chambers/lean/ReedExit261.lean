import ReedLift261

/-! Weak endpoints with nonzero first focal
    quantity belong to the matched chamber. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Chambers.Affine
def Empty (f:Coeff):=¬circuit f ∧ ∀ G,¬(field f).PeriodicOrbit G
variable {g:Coeff} {P:Base}
theorem Empty.push {A:Matrix2} {n:Plane} (h:Empty f) (he:Pushes A n f g):Empty g:=
  ⟨fun h'=>h.1 (he.inverse.orbital.carry_circuit h'),fun _ h'=>h.2 _ (he.conjugacy.symm.periodic h')⟩
theorem Empty.scale (h:Empty f) (hx:0<x):Empty (x • f):=by
  refine ⟨fun he=>h.1 ?_,fun _ hg=>h.2 _ ((clockChange f x hx.ne').symm.periodic hg)⟩
  simpa only [inv_smul_smul₀ hx.ne'] using scale_circuit (inv_pos.mpr hx) he
theorem Empty.reversed (h:Empty f):Empty (reverse f):=by
  have he:Empty (-f):=by
    refine ⟨fun he=>h.1 ?_,?_⟩
    · simpa only [neg_one_smul,neg_neg] using Chambers.reverse_circuit he
    intro G hg
    rw [←neg_one_smul ℝ f] at hg
    exact h.2 _ ((clockChange f (-1) (by norm_num)).symm.periodic hg)
  exact he.push (mirror_push _)
theorem Empty.clean (h:Empty P.W) (k:P.Loose):Hopf.Clean P.W 0:=by
  refine ⟨k.sole.1,k.sole.2.1,(SecWeak.origin ..).2.1,k.sole.simple,k.inf,h.1,fun _ _ he=>h.2 _ he.projects,?_⟩
  intro p he hd _;by_contra hn;exact hd.not_gt (k.sole.2.2 _ he hn)
theorem Approach.hot (h:Approach f P) (k:P.Valid) (hp:0<P.first) (he:Empty P.W):Base.negativeAccess (reverse f):=by
  have he':Empty P.op.W:=by rw [Base.op_eq];exact he.reversed
  have hc:P.op.Calm:=⟨k.loose.op,he'.clean k.loose.op,by rw [Base.op_first];exact neg_neg_of_pos hp⟩
  apply hc.negative (neg_nonpos.mpr k.pos.le)
  apply Hopf.approaches_of_frequent hc.available
  have hh:Continuous (fun w:Base×ℝ=>w.1.op.F 0 w.2):=by
    simpa only [comp_def] using Base.contF.comp (show Continuous (fun w:Base×ℝ=>(w.1.op,(0:ℝ),w.2)) by unfold Base.op Base.a Base.b Base.h Base.d Base.z;fun_prop)
  have ht:Tendsto (fun w:Base×ℝ=>w.1.op.F 0 w.2) (𝓝 (P,0)) (𝓝 P.op.W):=by
    rw [←P.op.start 0];exact hh.tendsto _
  apply ht.frequently
  refine h.mono ?_
  rintro w ⟨_,hh,hj⟩
  exact ⟨⟨w.1.op.origin _ _,by rw [Base.mark];exact mul_pos hh.1 (by positivity)⟩,hj⟩

theorem Approach.cool (h:Approach f P) (k:P.Valid) (hp:P.first<0) (ho:(field f).cycles.encard=1):
    Base.negativeAccess (reverse f):=by
  have hh:=k.shallowAt hp.le (fun he=>hp.ne he.1)
  have hc:Continuous (fun w:Base×ℝ=>w.1.prepared (-w.2)):=by
    unfold Base.prepared Base.w Base.k Base.a Base.b Base.d Base.z
    apply continuous_pi;intro i;fin_cases i <;>simp <;>fun_prop
  have he:∀ᶠ w:Base×ℝ in 𝓝 (P,0),OpenShallow (w.1.prepared (-w.2)):=
    (hc.tendsto (P,0)).eventually (Base.open_shallow.eventually_mem (by simpa using hh))
  obtain ⟨Q,hQ,R,hR,hb⟩:=mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hr,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp hR
  obtain ⟨w,⟨hv,hu,hj⟩,hw,hw'⟩:=(h.and_eventually (prod_mem_nhds hQ (Iio_mem_nhds hr.2))).exists
  have ho':(field (reverse f)).cycles.encard=1:=(congrArg Prod.fst (reverse_sizes f)).trans ho
  have hz:w.1.op.z<0:=neg_neg_of_pos hv.pos
  have hi:=hv.loose.op
  rw [←w.1.op_stop] at hu
  apply hi.absorb hz _ ho'
  apply hi.contract hz hu _ hj ho'
  intro s hs;rw [Base.op_op]
  exact hb (show (w.1,s)∈Q ×ˢ R from ⟨hw,ht ⟨hr.1.trans_le hs.1,hs.2.trans_lt hw'⟩⟩)

theorem weak_exit (k:Peak v a) (hw:(decode v).α=0) (hd:Dry v) (h:NearOne f v)
    (ho:(field f).cycles.encard=1) (hh:Fade.score (decode v)≠0)
    (he:0<Fade.score (decode v) → Empty (F v)):Base.negativeAccess (reverse f):=by
  have hu:onlyAt (F v) (a v):=(sole k).self_of_nhds hd
  obtain ⟨m,hm⟩:=found k.well hu
  obtain ⟨hr,hi⟩:=compact_ray k hw hd hm h
  obtain ⟨c,hc,hC⟩:=related k hw hr
  rcases lt_or_gt_of_ne hh with hh|hh
  · exact hi.cool hr.valid (hC.trans_lt (mul_neg_of_pos_of_neg hc hh)) ho
  apply hi.hot hr.valid ((mul_pos hc hh).trans_eq hC.symm)
  let r:=view v (a v) m
  have ht:tr r.f 0=0:=(trace hu).trans ((Ascend.trace ..).symm.trans (k.trace_eq.mpr hw))
  have hp:=hr.strong
  rw [Rotate.pause (r:=view v (a v) m) ht,Base.start] at hp
  exact (((he hh).push (residual hu)).scale hr.frame.1).push hp

theorem Last.weak_exit (h:Last f v) (ho:(field f).cycles.encard=1) (hw:(decode v).α=0)
    (hh:Fade.score (decode v)≠0):Base.negativeAccess (reverse f):=by
  obtain ⟨a,k⟩:=h.toShore.peak
  apply Reed.weak_exit k hw h.dry ((from_left v).frequently h.arrive) ho hh
  intro hp
  refine ⟨h.arrive.clear h.toShore ho,?_⟩
  intro G hG
  have hh:=k.surrounds _ hG
  obtain ⟨u,_,hu,he⟩:=launches hG hh
  obtain ⟨x,hx⟩:=visits ((sole k).self_of_nhds h.dry) k.height hG (he true)
  exact no_hit k hw (Fade.positive k hw hp) ((h.arrive.enter k ho).mono fun _ h=>h.2) hx.choose
end Chambers.Sct.Jump.Reed
