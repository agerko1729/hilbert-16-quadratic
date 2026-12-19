import PorticoSlope261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {B:Face}
lemma puncture (h:Guard f K) (hp:B.e∈rim K) (ha:(zeros f).Finite):∀ᶠ x in 𝓝 (0:ℝ),x≠0→0<Wheel.spin f (B.boundary h x):=by
  have he:∀ᶠ z in 𝓝 B.e,vel f z=0→z=B.e:=by
    have hs:IsClosed (zeros f \ {B.e}):=(ha.subset sdiff_subset).isClosed
    filter_upwards [hs.isOpen_compl.mem_nhds (show B.e∈(zeros f \ {B.e})ᶜ by simp)] with z hz hv
    by_contra hn;exact hz ⟨hv,hn⟩
  have h₀:B.boundary h 0=B.e:=by rw [Face.boundary,B.starts h hp,B.mid]
  rw [←h₀] at he
  filter_upwards [((B.continuous_boundary h).tendsto 0).eventually he] with x hx hn
  refine (h.moving (B.mem h x)).resolve_right fun hz=>hn ?_
  have ht:=congrArg B.u (hx hz)
  rwa [h₀,Face.boundary,B.u_point (B.pos h x).ne',B.u_mid] at ht
lemma chord (h:Guard f K) (hp:B.e∈rim K) (ha:(zeros f).Finite) (hv:Bound f K B.e v):∃a,B.X v<a*B.Y v ∧
    ∀ᶠx in 𝓝 (0:ℝ),(x<0→B.radius h x<1+a*x) ∧ (0<x→1+a*x<B.radius h x):=by
  obtain ⟨a,hs,he⟩:=project h hp hv
  obtain ⟨l,r,hr,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp (he.and (puncture h hp ha))
  let u:=fun x=>B.radius h x-a*x
  have hj:u 0=1:=by simp [u,B.starts h hp]
  have hc:Continuous u:=(B.continuous_radius h).sub (continuous_const.mul continuous_id)
  have hd (x:ℝ) (hx:x∈Ioo l r) (hn:x≠0):0<deriv u x:=by
    obtain ⟨he',hp'⟩:=ht hx
    have hy:=hp' hn
    have hh:=((B.rim_d h hy).fun_sub ((hasDerivAt_id' x).const_mul a)).deriv
    change deriv u x=_ at hh
    rw [hh,mul_one];exact sub_pos.mpr (he' hy)
  refine ⟨a,hs,?_⟩
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  constructor
  · intro hy
    have hm:StrictMonoOn u (Icc x 0):=strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn (by
      rw [interior_Icc];exact fun y h=>hd y ⟨hx.1.trans h.1,h.2.trans hr.2⟩ h.2.ne)
    exact sub_lt_iff_lt_add.mp ((hm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy).trans_eq hj)
  intro hy
  have hm:StrictMonoOn u (Icc 0 x):=strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn (by
    rw [interior_Icc];exact fun y h=>hd y ⟨hr.1.trans h.1,h.2.trans hx.2⟩ h.1.ne')
  exact lt_sub_iff_add_lt.mp (hj.symm.trans_lt (hm (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy))
variable {z:ℝ→Plane}
theorem cross (h:Guard f K) (ha:(zeros f).Finite) (hp:z t∈rim K) (hd:HasDerivAt z v t)
    (hv:Bound f K (z t) v):(∀ᶠu in 𝓝[<] t,z u∉inner K) ∧ (∀ᶠu in 𝓝[>] t,z u∈inner K):=by
  let B : Face := ⟨z t,h.nonzero hp.1⟩
  obtain ⟨a,hl,hh⟩:=chord (B:=B) h hp ha hv
  have hx:B.X (z t)=1:=B.x_mid
  have hy:B.Y (z t)=0:=by change (act B.N B.e).2=0;rw [←B.mid,B.point_frame];simp
  have hu:B.u (z t)=0:=B.u_mid
  have hx' : HasDerivAt (B.X ∘ z) (B.X v) t := (B.act_d hd).fst
  have hy' : HasDerivAt (B.Y ∘ z) (B.Y v) t := (B.act_d hd).snd
  have hu' : HasDerivAt (B.u ∘ z) (B.Y v) t := by
    apply (hy'.div hx' (by simp [hx])).congr_deriv
    simp [hx,hy]
  have hs:0<deriv (B.u ∘ z) t:=by rw [hu'.deriv];exact rise (B:=B) hv.1
  have hj:=rising_sign hs hu
  let gap:=fun u=>1+a*B.u (z u)-B.X (z u)
  have hh₀:gap t=0:=by simp [gap,hu,hx]
  have he:HasDerivAt gap (a*B.Y v-B.X v) t:=((hu'.const_mul a).const_add 1).fun_sub hx'
  have hm:=rising_sign (he.deriv.symm ▸ sub_pos.mpr hl) hh₀
  have hr:Tendsto (B.u ∘ z) (𝓝 t) (𝓝 0):=by simpa [hu] using hu'.continuousAt.tendsto
  have ht:∀ᶠs in 𝓝 t,0<B.X (z s):=hx'.continuousAt.eventually_const_lt (by simp [hx])
  constructor
  · filter_upwards [hj.2,hm.2,(hr.eventually hh).filter_mono nhdsWithin_le_nhds,ht.filter_mono nhdsWithin_le_nhds] with s hs hv hh hx hi
    exact ((B.inside h hx).mp hi).not_gt ((hh.1 hs).trans (sub_neg.mp hv))
  filter_upwards [hj.1,hm.1,(hr.eventually hh).filter_mono nhdsWithin_le_nhds,ht.filter_mono nhdsWithin_le_nhds] with s hs hv hh hx
  exact (B.inside h hx).mpr ((sub_pos.mp hv).trans (hh.2 hs))
end Chambers.Portico
