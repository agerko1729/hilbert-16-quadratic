import RichOpen261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
variable {P:Base} {r:ℝ}
theorem starts (P:Base) : advance P 0=P := by simp [advance]
theorem moves (P:Base) : Continuous (advance P) := by unfold advance;fun_prop
theorem approach (hf: ∃ᶠ t in 𝓝[>] (0:ℝ),pool (advance P (-t))) : ∃r,meets P r := by
  let b:=1+|P.a|+|P.d|
  have hbound {t r:ℝ} (ht:0<t) (h:Box (advance P (-t)) r) : r∈Icc (-b) b := by
    have h₀:=h.active
    obtain ⟨ha,_,_,hd⟩:=coordinates P (-t)
    unfold cap L at h₀
    rw [ha,hd] at h₀
    apply abs_le.mp
    by_contra! hn
    have h₁:1≤|r| := by unfold b at hn;linarith only [hn,abs_nonneg P.a,abs_nonneg P.d]
    have h₂ : P.d*r≤|P.d| * |r| := by rw [←abs_mul];exact le_abs_self _
    unfold b at hn
    nlinarith only [ht,h₀,h₂,h₁,sq_abs r,le_abs_self P.a,mul_lt_mul_of_pos_right hn (zero_lt_one.trans_le h₁),
      mul_le_mul_of_nonneg_left h₁ (abs_nonneg P.a)]
  by_contra! hn
  have hbad:∀ᶠ t in 𝓝 (0:ℝ),∀r∈Icc (-b) b,¬(0<t ∧ Box (past P (t,r)) r) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun r _=>not_frequently.mp (hn r)
  have ht:∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
  obtain ⟨t,⟨r,hr⟩,hs,he⟩:=(hf.and_eventually (ht.and (hbad.filter_mono nhdsWithin_le_nhds))).exists
  exact he r (hbound hs hr) ⟨hs,hr⟩
theorem back {F:Base→Prop} {t:ℝ} (ht:0<t) (hf:∀x∈Ico 0 t,F (advance P x)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), F (advance (advance P t) (-u)) := by
  have he:∀ᶠ u in 𝓝[>] (0:ℝ),0<u := self_mem_nhdsWithin
  filter_upwards [he,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with u hu hv
  rw [add];exact hf _ ⟨by linarith,by linarith⟩
structure Landing (P:Base) (r:ℝ) : Prop where
  touch : meets P r
  pos : 0<P.a
  time : 0<P.d
  merit : P.first<0
  gate : cap P r=0
theorem pool.finish (h:pool P) :
    ∃t r,0<t ∧ (∀x∈Ico 0 t,pool (advance P x)) ∧ Landing (advance P t) r := by
  let b:=R P (X P)
  have hstart:=h
  obtain ⟨s,hs⟩:=h
  have hp:0<b := hs.ticks
  have hb:¬pool (advance P b) := by
    rintro ⟨j,hj⟩
    have hh:=hj.ticks
    rw [timer] at hh
    change 0<b-b*(1+(X P)^2) at hh
    linarith only [hh,mul_nonneg hp.le (sq_nonneg (X P))]
  have hclosed:IsClosed {x|¬pool (advance P x)} := by
    exact ((isOpen_iff_mem_nhds.mpr fun Q (he:pool Q)=>he.near).preimage (moves P)).isClosed_compl
  obtain ⟨t,⟨ht,hn⟩,hu⟩:=(isCompact_Icc.inter_right hclosed).exists_isLeast
    (show (Icc 0 b ∩ {x|¬pool (advance P x)}).Nonempty from ⟨b,⟨hp.le,le_rfl⟩,hb⟩)
  have ht':0<t := lt_of_le_of_ne ht.1 (by rintro rfl;exact hn ((starts P).symm ▸ hstart))
  have hf:∀ x∈Ico 0 t,pool (advance P x) := by
    intro x hx;by_contra hd
    exact hx.2.not_ge (hu ⟨⟨hx.1,hx.2.le.trans ht.2⟩,hd⟩)
  obtain ⟨r,hr⟩:=approach (back ht' hf).frequently
  obtain ⟨ha,_,_,hd⟩:=coordinates P t
  have hv:0<(advance P t).a := by rw [ha];linarith only [hs.pos,ht']
  have hw:0<(advance P t).d := hd.symm ▸ hs.time
  have he:(advance P t).first<0 := by
    rw [first P t hs.time.ne']
    exact sub_neg.mpr (hs.merit.trans (mul_pos (mul_pos ht' hs.time) (by positivity)))
  refine ⟨t,r,ht',hf,hr,hv,hw,he,le_antisymm ?_ hr.space⟩
  exact le_of_not_gt fun hpos=>hn ⟨_,hr.extend hv hw he hpos⟩
end Chambers.Sct.Rich