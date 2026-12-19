import InletStays261

/-! A strict directional derivative at a closed ray gives
    a uniform interval of persistence for nearby closed rays. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
variable {a:Sheet}
theorem Root.test (h:Root (a.F t) x) (hw:t^2≤4*a.Δ) (hp:Pushes (a.F t)):
    ∀ᶠ p:Base in 𝓝 (a.F t,x),vel p.1 0=0 → D p≤0 → ∃y,Down p.1 y:=by
  obtain ⟨l,hl,hg⟩:=h.inside hw hp
  have hk (z:ℝ) (hz:z∈Icc l x):=regular (h.shelf hw z ⟨hl.1.trans_le hz.1,hz.2⟩) (a.mark t).1
  have hc:ContinuousAt (fun p:Base=>D (p.1,l)) (a.F t,x):=
    (hk l ⟨le_rfl,hl.2.le⟩).1.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
  have hi:∀ᶠ f in 𝓝 (a.F t),∀r∈Icc l x,Ready (f,r):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun z hz=>(hk z hz).2
  obtain ⟨W,hW,V,hV,hh⟩:=mem_nhds_prod_iff.mp (hk x ⟨hl.2.le,le_rfl⟩).2
  obtain ⟨b,c,hu,hu'⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [hc.eventually_const_lt hg,prod_mem_nhds (inter_mem hW hi) (Ioo_mem_nhds hl.2 hu.2)]
    with p hpos hnear he hD
  apply cut he hnear.2.1 hpos.le hD
  intro r hr
  rcases le_total r x with hy|hy
  · exact hnear.1.2 r ⟨hr.1,hy⟩
  exact hh (show (p.1,r)∈W ×ˢ V from ⟨hnear.1.1,hu' ⟨hu.1.trans_le hy,hr.2.trans_lt hnear.2.2⟩⟩)
theorem Root.advance (h:Root (a.F t) x) (hw:t^2≤4*a.Δ) (hp:Pushes (a.F t))
    (hd:∃b,fderiv ℝ D (a.F t,x) (g,b)<0):∃δ>(0:ℝ),∀ᶠ p:Base in 𝓝 (a.F t,x),
      D p=0 → ∀v∈Icc 0 δ,vel (p.1+v • g) 0=0 → ∃y,Down (p.1+v • g) y:=by
  obtain ⟨b,hb⟩:=hd
  let k:Base:=(g,b)
  let m:Base:=(a.F t,x)
  let W:=fun w:Base × ℝ=>w.1+w.2 • k
  have cW:Continuous W:=by unfold W;fun_prop
  have w₀:W (m,0)=m:=by simp [W]
  have hc:AnalyticAt ℝ D m:=(regular h.1 (a.mark t).1).1
  have hc':ContinuousAt (fun p=>fderiv ℝ D p k) m:=hc.fderiv.continuousAt.clm_apply continuousAt_const
  have hk:∀ᶠ p in 𝓝 m,AnalyticAt ℝ D p ∧ fderiv ℝ D p k<0 ∧
      (vel p.1 0=0 → D p≤0 → ∃y,Down p.1 y):=
    hc.eventually_analyticAt.and ((hc'.eventually_lt_const hb).and (h.test hw hp))
  rw [←w₀] at hk
  obtain ⟨A,hA,B,hB,hh⟩:=mem_nhds_prod_iff.mp ((cW.tendsto (m,0)).eventually hk)
  obtain ⟨l,r,hr,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨δ,hd,hd'⟩:=exists_between hr.2
  refine ⟨δ,hd,?_⟩
  filter_upwards [hA] with p hp he v hv he'
  have hz (r:ℝ) (hr':r∈Icc 0 δ):=hh (show (p,r)∈A ×ˢ B from ⟨hp,hsub ⟨hr.1.trans_le hr'.1,hr'.2.trans_lt hd'⟩⟩)
  let F:=fun r:ℝ=>D (p+r • k)
  have df (r:ℝ) (hr:r∈Icc 0 δ):HasDerivAt F (fderiv ℝ D (p+r • k) k) r:=by
    have dd:HasDerivAt (fun v:ℝ=>p+v • k) k r:=by simpa using ((hasDerivAt_id' r).smul_const k).const_add p
    exact (hz r hr).1.differentiableAt.hasFDerivAt.comp_hasDerivAt r dd
  have hs:StrictAntiOn F (Icc 0 δ):=strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r hr=>(df r hr).continuousAt.continuousWithinAt)
    (by intro r hr;rw [(df r (interior_subset hr)).deriv];exact (hz r (interior_subset hr)).2.1)
  have hD:F v≤F 0:=hs.antitoneOn ⟨le_rfl,hd.le⟩ hv hv.1
  have he'':F 0=0:=by simp [F,he]
  exact (hz v hv).2.2 he' (hD.trans_eq he'')
end Hit
end Chambers.Sct.Inlet
