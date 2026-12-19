import SkiesLineAcross261

/-! At equality of the line tests an attracting nest
passes through both signs. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w : Data} {s : ℝ}
theorem sealed (h : w.Roots) (ht : Turns w) (hl : (lo w).δ<0) (hr : (hi w).δ<0) : ¬circuit w.f := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  rcases circuit_type h (pivot h ht N) with hh|hh|hh
  · exact hl.not_gt hh.2.1
  · exact hr.not_gt hh.2.2
  exact hr.ne hh.2
theorem Hub.of_sign (h : w.Roots) (ht : tr w.f w.q≠0) (hh : ¬circuit w.f) (hw : Wake w)
    (hs : Tests.Signed (field w.f) w.q s) : Hub 1 w := by
  obtain ⟨G,hG⟩ := hw
  have hf : Turns w := by simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hG.focus
  have hz := (field_eval _ _).trans h.zn.2.1
  have hm := hs.member hz hG.orbit hG.around
  have hk := wraps h hf
  have hg := affine_good h hf ht
  have hi := h.chart.infty.1
  have he : Tests.Clean (field w.f) w.q := by
    intro G ha P r hp he
    have hh := (hs.2 G hp.1 ha).2 P r hp
    rw [he,sub_self,mul_zero] at hh;exact hh.false
  have he := he.no_neutral hk
  refine ⟨h,(regular_iff _).mpr (by rintro (h|h|h|h) <;> contradiction),?_⟩
  have hc : (field w.f).nest w.q=(field w.f).cycles := by
    ext G;exact ⟨fun hG=>hG.1,fun hG=>⟨hG,hz,hk _ hG.1⟩⟩
  have h₁ := (encard_le_one_iff_subsingleton.mpr hs.1).antisymm
    (one_le_encard_iff_nonempty.mpr ⟨_,hm.1⟩)
  rw [sizes,←hc,h₁];rfl
def hinge : Data := ⟨2,3,2,1,1,-20⟩
theorem hinge_roots : hinge.Roots := by constructor <;> norm_num [hinge]
theorem hinge_test : test hinge=0 := by norm_num [test,hinge]
theorem hinge_first : ell hinge<0 := by norm_num [ell,span,split,Data.D,rise,hinge]
theorem hinge_hub : ∃w,Hub 1 w ∧ test w=0 ∧ 0<tr w.f w.q := by
  have h := hinge_roots
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,hp,ht,hw⟩ := (hh.and (near_small h hinge_first)).exists
  let w := atRate hinge t
  have hr : w.Roots := at_roots h t
  have he : test w=0 := hinge_test
  have hv : 0<tr w.f w.q := at_pos h ht
  have hf := Lit.turns hr (s:=1) (.inr ⟨by simpa using hv,hw⟩)
  have hl : (lo w).δ<0 := by
    unfold Mast.δ lo w atRate rate Data.U₁ Data.m Data.N Data.skew hinge
    linarith only [hp.2]
  have had := Mast.delta_diff w
  rw [he,mul_zero] at had
  have hy := rate_saddle h t
  have hS : tr w.f w.s≤0 := by
    change hinge.B*tr w.f w.s=t+rise hinge*b hinge*(H hinge-b hinge) at hy
    norm_num [rise,b,H,split,Data.D,hinge] at hy
    linarith only [hy,hp.2]
  have hc := sealed hr hf hl ((sub_eq_zero.mp had).symm.trans_lt hl)
  exact ⟨w,Hub.of_sign hr hv.ne' hc hw (source_sign hr hv (contracts hr he.ge hv.le (.inl hS))),he,hv⟩

theorem source_pass : ∃w z,Branch 1 1 w ∧ Branch (-1) 1 z ∧ JoinedIn U w.f z.f := by
  obtain ⟨w,h,ht,hv⟩ := hinge_hub
  obtain ⟨z,hz,hj,hu,hk⟩ := h.tilted zero_lt_one ht.ge
  have he : Branch 1 1 z := ⟨hz,by simpa using hk,by simpa using pos_of_mul_pos_right hu hv.le⟩
  let F := fun c:ℝ=>{w with C:=c}
  have hh : Data.Smooth F w.C := by constructor <;> unfold F <;> fun_prop
  have hp : ∀ᶠ c in 𝓝[<] w.C,c∈Ioo 0 w.C := Ioo_mem_nhdsLT h.h.hC
  obtain ⟨c,hc,hc'⟩ := (hp.and ((h.kept zero_lt_one hh rfl).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ha,hb,hd⟩ := hc' ⟨h.h.k,h.h.hA,hc.2.trans h.h.hB,hc.1,h.h.v⟩
  refine ⟨_,_,he,⟨ha,?_,by simpa using pos_of_mul_pos_right hd hv.le⟩,hj.symm.trans hb⟩
  change 0<(-1)*(w.k*c-(w.k-1)*w.B)
  unfold test at ht;linarith only [ht,mul_lt_mul_of_pos_left hc.2 h.h.posK]

theorem singles_bound (hps : Bridges (Branch 1 1)) (hpn : Bridges (Branch 1 (-1)))
    (hms : Bridges (Branch (-1) 1)) (hmn : Bridges (Branch (-1) (-1))) : Last.tally 1 3 1≤4 := by
  have h := LineBridge.single_shore hms
  obtain ⟨w,z,hw,hz,hj⟩ := source_pass
  have hp := Arrivals.of_one hps hw ((h _ hz).prepend (.from_join hj))
  have hs := LineBridge.sink_arrive (.inl rfl) hp hpn
  have ht := LineBridge.sink_arrive (.inr rfl) h hmn
  apply Reaches.bound
  intro v hv he
  rcases lt_or_gt_of_ne he with he|he <;> rcases lt_or_gt_of_ne hv.trace with hf|hf
  · exact ht _ ⟨hv,by simpa using he,by simpa using hf⟩
  · exact h _ ⟨hv,by simpa using he,by simpa using hf⟩
  · exact hs _ ⟨hv,by simpa using he,by simpa using hf⟩
  exact hp _ ⟨hv,by simpa using he,by simpa using hf⟩
end Chambers.Skies.Median