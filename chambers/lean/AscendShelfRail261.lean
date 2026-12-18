import AscendShelfGrid261

/-! Select a continuous forcing ceiling through
the starting range but strictly below the unique
septic obstruction at its angular index. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
variable {p : Params} {x : U} {v : Site} {L : ℝ} {T : ℝ → ℝ}

theorem avoid (ho : ¬obstacle p) :
    ∃ T : ℝ → ℝ,Continuous T ∧ label p≤T p.q ∧
      ∀ r,angularGap r=angularGap p → Fault r → T r.q<label r := by
  by_cases he : ∃ r,angularGap r=angularGap p ∧ Fault r
  swap
  · exact ⟨fun _ => label p,continuous_const,le_rfl,fun r h k => (he ⟨r,h,k⟩).elim⟩
  obtain ⟨r,hq,hr⟩ := he
  have hn : p.q≠r.q := by
    intro h
    apply ho
    unfold obstacle
    rw [h,←hq]
    exact hr.2.2.2.2
  let T := fun q => label r-1+(q-r.q)/(p.q-r.q)*(label p-label r+1)
  refine ⟨T,by unfold T;fun_prop,?_,?_⟩
  · unfold T
    rw [div_self (sub_ne_zero.mpr hn)]
    linarith
  intro a ha hw
  rw [hw.same hr (ha.trans hq.symm)]
  simp [T]

def nest (x : U) (p : Params) (L : ℝ) (T : ℝ → ℝ) :=
  {v | GoodPair x v ∧ angularGap (form v)=angularGap p ∧ (form v).q≤p.q ∧
    label (form v)∈Icc L (T (form v).q)}

theorem GoodPair.track (h : GoodPair x v) : Nonempty (Approach x v) :=
  h.1.approach h.2.range (grounded h.2.focus)

def track (p : Params) (a L d : ℝ) (T : ℝ → ℝ) (q : ℝ) :=
  let r := form (plan p ((q,a),0))
  plan p ((q,a),forcing r a (L+d*(T q-L)))

theorem track_label (p : Params) (a L d : ℝ) (T : ℝ → ℝ) (q : ℝ) :
    label (form (track p a L d T q))=L+d*(T q-L) := by
  let r := form (plan p ((q,a),0))
  change (forcing r a _-offset r*(1-a))/scale r a=_
  rw [forcing,add_sub_cancel_left,mul_div_cancel_right₀ _ (scale_pos _ _).ne']

theorem track_good (h : Approach x v) (_he : angularGap h.chart=angularGap p)
    {d : ℝ} (hT : Continuous T) : ContinuousAt (track p h.chart.A L d T) h.chart.q := by
  have hq : 0<h.chart.q := h.range.left
  have hk : 0<1-h.chart.q := sub_pos.mpr h.range.right
  have hr : 0<1+h.chart.q-(1-h.chart.q)*h.chart.A := h.room_pos
  unfold track
  simp only [Approach.chart,form] at hq hk hr
  simp only [plan,forcing,offset,scale,room,form,Params.k,shellC]
  fun_prop (disch:=positivity)

theorem nudge (hv : v∈nest x p L T) (hc : Continuous T) (hT : ∀ q∈strip p,L<T q) :
    ∃ w∈nest x p L T,w.1.1<v.1.1 := by
  obtain ⟨hp,he,hq,hl,hu⟩ := hv
  obtain ⟨h⟩ := hp.track
  let r := h.chart
  have hq' := h.strength.1
  have hd : 0<T r.q-L := sub_pos.mpr (hT r.q ⟨hq'.le,hq⟩)
  let d := (label r-L)/(T r.q-L)
  have h₁ : 0≤d := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h₂ : d≤1 := (div_le_one hd).mpr (sub_le_sub_right hu _)
  let f := track p r.A L d T
  have ht : f r.q=v := by
    have hw : L+d*(T r.q-L)=label r := by unfold d;rw [div_mul_cancel₀ _ hd.ne'];ring
    simp only [f,track]
    rw [hw]
    have hh : forcing (form (plan p ((r.q,r.A),0))) r.A (label r)=r.e := by
      change forcing (form (plan p ((r.q,r.A),r.e))) r.A (label r)=r.e
      rw [h.on_plan he];exact label_force r
    rw [hh];exact h.on_plan he
  have hw : Tendsto f (𝓝[<] r.q) (𝓝 v) := by
    rw [←ht]
    exact (track_good h he hc).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨q,hq',hh⟩ := ((show ∀ᶠ q in 𝓝[<] r.q,q∈Ioo (1/3) r.q from Ioo_mem_nhdsLT hq').and
    (hw.eventually hp.persists)).exists
  have hU := hq'.2.le.trans hq
  have hg := sub_pos.mpr (hT q ⟨hq'.1.le,hU⟩)
  refine ⟨f q,⟨hh rfl,?_,hU,?_⟩,hq'.2⟩
  · exact gap_swivel (m:=0) ((by norm_num : (0:ℝ)<1/3).trans hq'.1) (hq'.2.trans h.range.right)
  change label (form (track _ _ _ _ _ _))∈Icc L (T q)
  rw [track_label]
  exact ⟨le_add_of_nonneg_right (mul_nonneg h₁ hg.le),by
    linarith only [mul_le_mul_of_nonneg_right h₂ hg.le]⟩

end Chambers.Ascend.Shelf