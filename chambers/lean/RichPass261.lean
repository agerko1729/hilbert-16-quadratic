import RichEnergy261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Wheel Cut
variable {P:Base}
theorem impossible {G:Set Plane} (hg:(field P.W).PeriodicOrbit G)
    (he:∀p∈G,p≠0 → Energy.slope P p<0) : False := by
  have hn : ∀p∈G,p≠0:=by
    obtain ⟨z,T,hz,hG⟩:=Lift.of_periodic hg
    intro p hp
    obtain ⟨t,rfl⟩ : p∈range (affine ∘ z) := by rw [lift_eq hG];exact hp
    intro e
    apply hz.toTrajectory.affine_moving (hz.interior t).ne'
    change affine (z t)=0 at e
    rw [e]
    exact (seen P).zero
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩:=hg
  have hdec:StrictAnti (fun t=>Energy.J P (z t)):=by
    apply strictAnti_of_deriv_neg
    intro t
    have hv:HasDerivAt z (vel P.W (z t)) t:=by rw [←field_eval];exact hz t
    rw [(Energy.step P hv).deriv]
    exact he _ (mem_range_self t) (hn _ (mem_range_self t))
  have hh:=hdec hT
  change Energy.J P (z T)<Energy.J P (z 0) at hh
  rw [show z T=z 0 by simpa using ht 0] at hh;exact lt_irrefl _ hh
theorem clear_near (h:FreeWall P) : ∀ᶠ Q in 𝓝 P,pool Q → FreeWall Q := by
  obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp (Energy.still P h.2)
  obtain ⟨u,hu,hv⟩:=Metric.mem_nhds_iff.mp hB
  have ht:=Base.contW.tendsto P
  have hs:=ht.eventually (Limit.simple_no_circuit h.1.simple h.1.infinite h.1.nocircuit)
  have hw: Tendsto (fun Q:Base=>(Q.W,(0:Plane))) (𝓝 P) (𝓝 (P.W,0)):=ht.prodMk_nhds tendsto_const_nhds
  filter_upwards [hA,hs,hw.eventually (h.1.capture hu)] with Q hq hs hh he
  obtain ⟨r,hr⟩:=he
  refine ⟨⟨(seen Q).zero,(seen Q).det,(SecWeak.origin ..).2.1,hr.outer.simple,hr.outer.angle.1,hs,?_,?_⟩,hr.merit⟩
  · intro z T hz
    have hg:=hz.projects
    apply impossible hg
    intro p hp hn
    exact hAB (show (Q,p)∈A×ˢB from ⟨hq,hv ((hh _ hg).2 hp)⟩) hn
  intro q hz hd ht
  by_contra hn
  exact (hr.last hz hd hn).ne ht
theorem pass (h:FreeWall P) {t:ℝ} (ht:0≤t) (hu:∀x∈Icc 0 t,pool (advance P x)) :
    FreeWall (advance P t) := by
  by_contra hn
  have ho:IsOpen {Q:Base|pool Q ∧ FreeWall Q}:=by
    apply isOpen_iff_mem_nhds.mpr
    intro Q hQ
    filter_upwards [hQ.1.near,clear_near hQ.2] with R he hr
    exact ⟨he,hr he⟩
  let S:= (advance P ⁻¹' {Q:Base|pool Q ∧ FreeWall Q})ᶜ
  have hc:IsCompact (Icc 0 t ∩ S):=isCompact_Icc.inter_right (ho.preimage (moves P)).isClosed_compl
  obtain ⟨s,⟨hs,hbad⟩,hmin⟩:=hc.exists_isLeast ⟨t,⟨ht,le_rfl⟩,fun e=>hn e.2⟩
  have he:0<s:= lt_of_le_of_ne hs.1 (by
    rintro rfl
    exact hbad ⟨hu 0 hs,(starts P).symm ▸ h⟩)
  have hh:∀x∈Ico 0 s, FreeWall (advance P x):=by
    intro x hx;by_contra hw
    exact hx.2.not_ge (hmin ⟨⟨hx.1,hx.2.le.trans hs.2⟩,fun e=>hw e.2⟩)
  exact hbad ⟨hu s hs,(hu s hs).caught (back he hh).frequently⟩
theorem land (h:FreeWall P) (he:pool P) :
    ∃t r,0<t ∧ (∀x∈Ico 0 t,pool (advance P x) ∧ FreeWall (advance P x)) ∧ Landing (advance P t) r := by
  obtain ⟨t,r,ht,hu,hv⟩:=he.finish
  exact ⟨t,r,ht,fun x hx=>⟨hu x hx,pass h hx.1 fun y hy=>hu y ⟨hy.1,hy.2.trans_lt hx.2⟩⟩,hv⟩
end Chambers.Sct.Rich