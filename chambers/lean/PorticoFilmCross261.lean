import PorticoTilt261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {z:ℝ→Plane}
theorem crossing (h:Guard f K) (ha:(zeros f).Finite) (hp:z t∈rim K) (hd:HasDerivAt z v t)
    (hv:Tilt f K (z t) v):(∀ᶠu in 𝓝[<] t,z u∉inner K) ∧ (∀ᶠu in 𝓝[>] t,z u∈inner K):=by
  let B : Face := ⟨z t,h.nonzero hp.1⟩
  have hh:=leaning (B:=B) h hp ha hv
  have hx:B.X (z t)=1:=B.x_mid
  have hy:B.Y (z t)=0:=by change (act B.N B.e).2=0;rw [←B.mid,B.point_frame];simp
  have hu:B.u (z t)=0:=B.u_mid
  have hx' : HasDerivAt (B.X ∘ z) (B.X v) t := (B.act_d hd).fst
  have hy' : HasDerivAt (B.Y ∘ z) (B.Y v) t := (B.act_d hd).snd
  have hu' : HasDerivAt (B.u ∘ z) (B.Y v) t := by
    apply (hy'.div hx' (by simp [hx])).congr_deriv
    simp [hx,hy]
  have hr:Tendsto (B.u ∘ z) (𝓝[≠] t) (𝓝 0):=by simpa [hu] using hu'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd:=((hasDerivAt_iff_tendsto_slope.mp hx').prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hu')).prodMk_nhds hr
  have ht:∀ᶠs in 𝓝 t,0<B.X (z s):=hx'.continuousAt.eventually_const_lt (by simp [hx])
  have hL:∀ᶠs in 𝓝[≠] t,(s<t→z s∉inner K) ∧ (t<s→z s∈inner K):=by
    filter_upwards [hd.eventually hh,ht.filter_mono nhdsWithin_le_nhds] with s hs hX
    obtain ⟨a,ha,hh⟩:=hs
    simp only [slope_def_module,smul_eq_mul,comp_apply,hx,hu,sub_zero] at ha
    change B.radius h (B.u (z s))=1+a*B.u (z s) at hh
    have hj:0<(s-t)⁻¹*(B.radius h (B.u (z s))-B.X (z s)):=by rw [hh];linarith only [ha]
    exact ⟨fun hs he=>((B.inside h hX).mp he).not_ge (sub_nonpos.mp (neg_of_mul_pos_right hj (inv_lt_zero.mpr (sub_neg.mpr hs)).le).le),
      fun hs=>(B.inside h hX).mpr (sub_pos.mp (pos_of_mul_pos_right hj (inv_pos.mpr (sub_pos.mpr hs)).le))⟩
  constructor
  · filter_upwards [hL.filter_mono (nhdsWithin_mono _ (fun _ h=>(show _<t from h).ne)),eventually_mem_nhdsWithin] with u hu hv
    exact hu.1 hv
  filter_upwards [hL.filter_mono (nhdsWithin_mono _ (fun _ h=>(show t<_ from h).ne')),eventually_mem_nhdsWithin] with u hu hv
  exact hu.2 hv
end Chambers.Portico
