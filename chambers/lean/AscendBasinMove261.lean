import AscendBasinEqual261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
variable {p : Params}

theorem Mark.margin (h : Mark p) (hf : Hopf.first (model p) (vertex p)=0) : 2*(1+p.A)*p.θ<p.β := by
  refine lt_of_le_of_ne h.beta ?_
  intro he
  have hv := h.first
  rw [hf,mul_zero,eq_comm,mul_eq_zero] at hv
  have hu := hv.resolve_left h.toArea.pos.ne'
  have hs := h.strength
  unfold Focused.strength at hs
  have hh : 0<p.A*(1+p.q)-p.k := by unfold Params.k;linarith only [hs,h.toArea.large]
  have hp := mul_pos (mul_pos h.theta (add_pos zero_lt_one h.toArea.pos)) hh
  unfold score at hu
  rw [←he] at hu
  unfold Params.k at hu hp
  linarith only [hu,hp]

theorem near_sheet (h : Index p) (ha : 0<p.A) (hs : 5≤Focused.strength p)
    (hf : 2*(1+p.A)*p.θ<p.β) (hz : p.α=0) (hv : 0<score p) : Mark p := by
  have ht := add_pos zero_lt_one ha
  have hk := h.k_pos
  have hw : p.f p.p=(p.k-p.q*p.A)/(p.k*(1+p.A)^2) := by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  have hcut : p.β*p.f p.p≤p.θ := by
    rw [hw,←mul_div_assoc,div_le_iff₀ (mul_pos hk (sq_pos_of_pos ht))]
    unfold score at hv;linarith only [hv]
  have hb : p.θ<p.β := by linarith only [hf,h.theta,mul_pos ha h.theta]
  refine ⟨⟨h,hs,hz.ge,hf.le,hcut,?_,?_⟩,hz⟩
  · intro _;simpa [hz] using hcut
  intro _;rw [hz];exact (mul_pos ha (sub_pos.mpr hb)).le

theorem Mark.close_sheet (h : Mark p) (hp : 5<Focused.strength p)
    (hf : Hopf.first (model p) (vertex p)=0) :
    ∀ᶠ z in 𝓝 (p.A,p.e), 0<score (sheet p z) → Mark (sheet p z) := by
  have ho : liftSheet p (p.A,p.e)=base p := by simp [liftSheet,h.ceiling,base]
  have hb : ContinuousAt (fun z : Plane => (sheet p z).β) (p.A,p.e) :=
    (beta_cont p (liftSheet p (p.A,p.e)) h.toArea.pos).comp (lift_continuous p).continuousAt
  have hs : ContinuousAt (fun z : Plane => (1+2*p.q)*(1+z.1)) (p.A,p.e) := by fun_prop
  have hg : ContinuousAt (fun z : Plane => 2*(1+z.1)*p.θ) (p.A,p.e) := by fun_prop
  have hj : 2*(1+p.A)*p.θ<(sheet p (p.A,p.e)).β := by rw [sheet,ho,original];exact h.margin hf
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds h.toArea.pos),
    hs.eventually_mem (Ioi_mem_nhds hp),hg.eventually_lt hb hj] with z ha hs hh hv
  have hi := h.toArea.toIndex.fit (liftSheet p z)
  apply near_sheet hi ha hs.le hh _ hv
  rw [Params.α,height_eq (hi.range ha)]
  change -(Ascend.ceiling p z.1 z.2-Ascend.ceiling p z.1 z.2)/_=0
  simp

theorem Mark.bias_pos (h : Mark p) (hf : Hopf.first (model p) (vertex p)=0)
    {e : ℝ} (he : p.e<e) : 0<score (sheet p (p.A,e)) := by
  have hpos : p.q*p.A-p.k<0 := by
    have hl := h.below hf
    rw [Focused.u,lt_div_iff₀ (add_pos zero_lt_one h.range.1)] at hl
    unfold Params.k
    linarith only [hl]
  have hbase : score p=0 := by
    have hh := h.first
    rw [hf,mul_zero,eq_comm,mul_eq_zero] at hh
    exact hh.resolve_left h.range.1.ne'
  have hb : (sheet p (p.A,e)).β<p.β := by
    apply (div_lt_div_iff_of_pos_right (add_pos zero_lt_one h.range.1)).mpr
    have hv : (sheet p (p.A,e)).R (-1)=p.R (-1)-(1+p.A)*(e-p.e) := by
      unfold Params.R
      change p.q*p.xNull (-1)^2+(1-p.A+-1)*p.xNull (-1)+p.C*(-1)^2+e*(-1)+Ascend.ceiling p p.A e=_
      rw [←h.ceiling]
      unfold Ascend.ceiling
      ring
    rw [hv]
    exact sub_lt_self _ (mul_pos (add_pos zero_lt_one h.range.1) (sub_pos.mpr he))
  rw [←hbase]
  exact add_lt_add_left (mul_lt_mul_of_neg_left hb hpos) _

theorem Mark.move (h : Mark p) (hp : 5<Focused.strength p) (hf : Hopf.first (model p) (vertex p)=0)
    {P : Base → Prop} (hP : ∀ᶠ v in 𝓝 (base p), P v) :
    ∃ v, v.1<p.A ∧ p.e<v.2.1 ∧ Mark (fit p v) ∧
      0<Hopf.first (model (fit p v)) (vertex (fit p v)) ∧ P v := by
  have he : liftSheet p (p.A,p.e)=base p := by simp [liftSheet,h.ceiling,base]
  rw [←he] at hP
  obtain ⟨A,hA,B,hB,hU⟩ := mem_nhds_prod_iff.mp ((h.close_sheet hp hf).and
    ((lift_continuous p).continuousAt.eventually hP))
  obtain ⟨e,he,hb⟩ := (eventually_mem_nhdsWithin.and
    (show ∀ᶠ x in 𝓝[>] p.e, x∈B from nhdsWithin_le_nhds hB)).exists
  have hs := h.bias_pos hf he
  have hc : ContinuousAt (fun a => score (sheet p (a,e))) p.A :=
    ((score_cont p (liftSheet p (p.A,e)) h.toArea.pos).comp (lift_continuous p).continuousAt).comp
      (f:=fun a : ℝ => (a,e)) (x:=p.A) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨a,ha,hb',hh⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ x in 𝓝[<] p.A, x∈A from nhdsWithin_le_nhds hA).and
      ((hc.eventually_mem (Ioi_mem_nhds hs)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨h₀,h₂⟩ := hU (show (a,e)∈A ×ˢ B from ⟨hb',hb⟩)
  have h₁ := h₀ hh
  have hi := h₁.first.symm ▸ mul_pos h₁.toArea.pos hh
  exact ⟨liftSheet p (a,e),ha,he,h₁,pos_of_mul_pos_right hi (pow_nonneg h₁.freq_pos.le _),h₂⟩

end Chambers.Ascend.Basin
