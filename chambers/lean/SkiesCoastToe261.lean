import SkiesCoastWind261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Run
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq sig_neg cQ cP)
variable {w:Data} (g:Arc w) {f:Coeff} (v:Run f) (h:Wind w f) {t:ℝ}
theorem faster:∀ᶠ x in 𝓝 g.toe,g.floorY<x.2 → 0<speed g h (!h.dir) x:=by
  let b:= !h.dir
  let R:=fun x:Plane=>g.rim b x.2
  let F:=fun x:Plane=>lift g h b x*σ b*Q (R x)+x.2*P w (R x)
  have hu:R g.toe=g.toe:=g.start_rim b
  have hc:Continuous F:=by
    have hr:Continuous R:=(g.crim b).comp continuous_snd
    have hj:=g.cwing b
    have hq:=cQ;have hp:=cP w
    unfold F lift;fun_prop
  have he:0<F g.toe:=by unfold F;rw [hu,g.toeQ,mul_zero,zero_add];exact mul_pos g.toe_pos g.toeP
  filter_upwards [hc.continuousAt.eventually_const_lt he] with x hx hy
  have ht:0<σ b*Q (R x):=g.face b hy
  have he:speed g h b x*(σ b*Q (R x))=F x:=by
    have hn:Q (R x)≠0:=right_ne_zero_of_mul ht.ne'
    change (lift g h b x-σ h.dir*x.2*(P w (R x)/Q (R x)))*(σ b*Q (R x))=_
    unfold F
    rw [show σ b= -σ h.dir from sig_neg _]
    field_simp
    linear_combination x.2*P w (R x)*sig_sq h.dir
  exact pos_of_mul_pos_left (hx.trans_eq he.symm) ht.le
theorem before {a:ℝ→ℝ} {u:ℝ} (ht:HasDerivAt a u t) (hp:0<u) (he:a t=0):
    ∀ᶠ x in 𝓝[<] t,a x<0:=by
  have hd:=eventually_nhdsWithin_sign_eq_of_deriv_pos (ht.deriv.symm ▸ hp) he
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy ht
  exact sign_eq_neg_one_iff.mp (hy.trans (sign_neg (sub_neg.mpr ht)))
theorem beyond (he:v.a t=g.toe):∀ᶠ s in 𝓝[<] t,0<σ (!h.dir)*Q (v.a s):=by
  let T:=fun t=>σ h.dir*Q (v.a t)
  have hd:HasDerivAt T (v.u t*P w g.toe*g.toe.2) t:=by
    apply ((((v.dx h t).fun_mul (v.dy h t)).add_const 1).const_mul (σ h.dir)).congr_deriv
    rw [he,g.toeQ];linear_combination (v.u t*P w g.toe*g.toe.2)*sig_sq h.dir
  have hv:=before hd (mul_pos (mul_pos (v.pos t) g.toeP) g.toe_pos) (by unfold T;rw [he,g.toeQ,mul_zero])
  filter_upwards [hv] with s hs;rw [sig_neg,neg_mul,neg_pos];exact hs
include h in
theorem cannot_toe (he:v.a t=g.toe) (hh:∀ᶠ s in 𝓝[<] t,v.a s∈g.cup):False:=by
  let b:= !h.dir
  have hs:Tendsto v.a (𝓝[<] t) (𝓝 g.toe):=he ▸ (v.cont.tendsto t).mono_left nhdsWithin_le_nhds
  have hu:∀ᶠ s in 𝓝[<] t,0<deriv (g.D b ∘ v.a) s:=by
    filter_upwards [hh,hs.eventually (faster g h),beyond g v h he] with s ha hu hv
    rw [(dgap g v h b ha.1).deriv]
    exact mul_pos (v.pos _) (add_pos (mul_pos (hu ha.1) (ha.2 b)) (mul_pos h.pos hv))
  obtain ⟨a,ha,hj⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (hh.and hu)
  have hi:StrictMonoOn (g.D b ∘ v.a) (Icc a t):=strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((g.cD b).comp v.cont).continuousOn (by rw [interior_Icc];exact fun r hr=>(hj hr).2)
  obtain ⟨u,h₁,h₂⟩:=exists_between (show a<t from ha)
  have hf:=((hj ⟨h₁,h₂⟩).1.2 b).trans (hi ⟨h₁.le,h₂.le⟩ ⟨ha.le,le_rfl⟩ h₂)
  change 0<g.D b (v.a t) at hf
  rw [he] at hf;simp [Arc.D,Arc.toe,g.start] at hf
end Chambers.Skies.Median.Coast.Run