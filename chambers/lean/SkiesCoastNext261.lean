import SkiesCoastSwing261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wind
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq)
open FourCycles (launch markRay)
variable {w:Data} {f:Coeff} (h:Wind w f) (hw:w.Roots) {z:ℝ→Space} {x:ℝ}
theorem after {a:ℝ→ℝ} {t u:ℝ} (ht:HasDerivAt a u t) (hp:0<u) (he:a t=0):
    ∀ᶠ x in 𝓝[>] t,0<a x:=by
  have hd:=eventually_nhdsWithin_sign_eq_of_deriv_pos (ht.deriv.symm ▸ hp) he
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy ht
  exact sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr ht)))
include hw in
theorem launch_Q (x:ℝ):Q (launch w.q x)=x*w.q.2:=by
  have he:Q w.q=0:=by unfold Q;rw [←hw.transverse,hw.zn.2.1];rfl
  unfold Q launch at *;dsimp;linarith only [he]
include h hw
theorem missed (hz:Trajectory f z) (hp:∀t,0<(z t).2) (t:ℝ):affine (z t)≠w.q:=by
  intro he
  apply hz.moving t
  have hd:vel f (affine (z t))=0:=by rw [he,←field_eval,h.base hw]
  unfold compact radial;rw [hom_affine (hp _).ne',hd];simp
theorem away (hz:Trajectory f z) (hp:∀t,0<(z t).2) (hx:0<x) (h₀:affine (z 0)=launch w.q x):
    ∃d,0<d ∧∀t∈Ioo 0 d,(affine (z t)).2≠w.q.2:=by
  let y:=fun t=>σ h.dir*((affine (z t)).2-w.q.2)
  have hv:HasDerivAt y ((z 0).2*(x*w.q.2)) 0:=by
    apply ((((Run.of_sphere hz hp).dy h 0).sub_const w.q.2).const_mul (σ h.dir)).congr_deriv
    change σ h.dir*((z 0).2*(σ h.dir*Q (affine (z 0))))=_
    rw [h₀,launch_Q hw];linear_combination ((z 0).2*(x*w.q.2))*sig_sq h.dir
  have he:y 0=0:=by simp [y,h₀,launch]
  have ht:=after hv (mul_pos (hp _) (mul_pos hx (center_level hw))) he
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.mono fun _ hu=>sub_ne_zero.mp (right_ne_zero_of_mul hu.ne'))
theorem successor (hz:Trajectory f z) (hs:Settled w z) (hp:∀t,0<(z t).2)
    (hx:0<x) (h₀:affine (z 0)=launch w.q x):
    ∃ t y, 0<t ∧ 0<y ∧ affine (z t)=launch w.q y ∧
      (field f).FirstHit (markRay w.q) (launch w.q x) (launch w.q y):=by
  let m:=w.q
  obtain ⟨a,ha,ha₁,ha₂⟩:=h.later hw hz hs hp
  obtain ⟨b,hb,hb'⟩:=h.away hw hz hp hx h₀
  have hc:Continuous (affine ∘ z):=continuous_iff_continuousAt.mpr fun t=>
    (hz.affine_rate (hp t).ne').continuousAt
  let S:=Icc b a ∩ {t|m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk:IsCompact S:=isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi:a∈S:=⟨⟨le_of_not_gt (fun e=>hb' _ ⟨ha,e⟩ ha₂),le_rfl⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩:=hk.exists_isMinOn ⟨_,hi⟩ continuous_id.continuousOn
  have ht':=hb.trans_le ht.1.1
  have hpos:=lt_of_le_of_ne ht.2.1 (fun e=>h.missed hw hz hp _ (Prod.ext e.symm ht.2.2))
  have h₁:affine (z t)=launch m ((affine (z t)).1-m.1):=Prod.ext (by simp [launch]) (by simpa [launch] using ht.2.2)
  have hh:∀s∈Ioo 0 t,affine (z s)∉markRay m:=by
    rintro s hs ⟨r,hr,hv⟩
    have hy:(affine (z s)).2=m.2:=by rw [←hv];simp [launch]
    have hs':b≤s:=le_of_not_gt (fun e=>hb' _ ⟨hs.1,e⟩ hy)
    have hc:m.1≤(affine (z s)).1:=by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.2.not_ge (hm ⟨⟨hs',hs.2.le.trans ht.1.2⟩,hc,hy⟩)
  have hr:=Ascend.clock_hit hz hp ht' hh
  rw [h₀,h₁] at hr
  exact ⟨t,_,ht',sub_pos.mpr hpos,h₁,hr⟩
end Chambers.Skies.Median.Coast.Wind