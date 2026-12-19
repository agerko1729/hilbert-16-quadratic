import JettyBase261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
theorem backward {D:ℝ→ℝ} (h:ContinuousOn D (Icc l u)) (hu:D u<0)
    (hd:∀ y∈Ioo l u,D y=0 → 0<deriv D y):∀ y∈Icc l u,D y≤0:=by
  intro y hy;by_contra! hn
  have hit (z:ℝ) (hz:z∈Icc l u) (he:0<D z):∃ w∈Ioo z u,D w=0:=by
    obtain ⟨w,hw,hh⟩:=intermediate_value_Icc' hz.2 (h.mono (Icc_subset_Icc_left hz.1)) ⟨hu.le,he.le⟩
    exact ⟨w,⟨hw.1.lt_of_ne (fun e=>he.ne' (e.symm ▸ hh)),hw.2.lt_of_ne (fun e=>hu.ne (e ▸ hh))⟩,hh⟩
  let J:=Icc l u ∩ D ⁻¹' {0}
  have hc:IsCompact J:=isCompact_Icc.of_isClosed_subset (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨w,hw,hz⟩:=hit y hy hn
  have hr:w∈J:=⟨⟨hy.1.trans hw.1.le,hw.2.le⟩,hz⟩
  obtain ⟨a,ha,hm⟩:=hc.exists_isGreatest ⟨w,hr⟩
  have he:D a=0:=ha.2
  have ha':a∈Ioo l u:=⟨(hy.1.trans_lt hw.1).trans_le (hm hr),ha.1.2.lt_of_ne (fun e=>hu.ne (e ▸ he))⟩
  have h₁:=eventually_nhdsWithin_sign_eq_of_deriv_pos (hd _ ha' he) he
  obtain ⟨b,hb,ht⟩:=((show ∀ᶠ b in 𝓝[>] a,b∈Ioo a u from Ioo_mem_nhdsGT ha'.2).and
    (h₁.filter_mono nhdsWithin_le_nhds)).exists
  have hp:=sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hb.1)))
  obtain ⟨t,ht,h₀⟩:=hit b ⟨(ha'.1.trans hb.1).le,hb.2.le⟩ hp
  have hh:=hb.1.trans ht.1
  exact hh.not_ge (hm ⟨⟨(ha'.1.trans hh).le,ht.2.le⟩,h₀⟩)
def rail (z:Space) (b s K y:ℝ):=K*e z*(y+b*e z)^(-s)
theorem rail_rate (he:0<y+b*e v):HasDerivAt (rail v b s K) (-s*rail v b s K y/(y+b*e v)) y:=by
  have ht:=((hasDerivAt_id' y).add_const (b*e v)).rpow_const (p:= -s) (Or.inl he.ne')
  apply (ht.const_mul (K*e v)).congr_deriv
  rw [Real.rpow_sub he,Real.rpow_one]
  unfold rail;ring
theorem edge_rate:HasDerivAt (edge v) (-B v/N v) y:=by
  apply (((hasDerivAt_id' y).div_const (N v)).const_sub 1 |>.const_mul (B v)).congr_deriv
  ring
end Chambers.Jetty.Triangle