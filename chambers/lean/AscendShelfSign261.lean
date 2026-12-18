import AscendShelfPulse261

/-! A uniform sign interval for negative ordinary
weak foci, even with varying homogeneous data. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace)
open FourCycles.Focus.General (D4 mode F4)
open RootsChart (cut Smooth cut_smooth)
variable {f : Coeff} {p : Plane}

theorem ordinary_negative (h : ZeroTrace (field f) p) (he : vel f p=0) (hn : first f p<0) :
    ∀ᶠ z : Mark × ℝ in 𝓝 ((f,p),0), 0<z.2 → ZeroTrace (field z.1.1) z.1.2 → vel z.1.1 z.1.2=0 →
      first z.1.1 z.1.2<0 → displacement z.1 z.2<0 := by
  obtain ⟨H⟩ := h.sectionFlow
  let P := fun z : Mark × ℝ => (data z.1,z.2)
  let F := Signed.gap H ∘ P
  let G := cut F (fun _ => 0)
  let W := cut G (fun _ => 0)
  have ha : AnalyticAt ℝ P ((f,p),0) := (data_smooth.comp contDiff_fst).contDiffAt.analyticAt.prod analyticAt_snd
  have hf : AnalyticAt ℝ F ((f,p),0) := (Signed.gap_analytic H).comp (f:=P) (x:=((f,p),0)) ha
  have hz : Smooth (fun _ : Mark => (0:ℝ)) (f,p) := fun _ => contDiffAt_const
  have hF : Smooth F ((f,p),0) := fun n => hf.contDiffAt
  have hW : Smooth W ((f,p),0) := cut_smooth (cut_smooth hF hz rfl) hz rfl
  have hv : ∀ᶠ w in 𝓝 (f,p), ZeroTrace (field w.1) w.2 → vel w.1 w.2=0 → first w.1 w.2<0 →
      F (w,0)=0 ∧ G (w,0)=0 ∧ W (w,0)<0 := by
    filter_upwards [jet_form H] with w hw ht hz hs
    let a := mode (field w.1) w.2
    have hd : D4 a<0 := by change 8*D4 a<0 at hs;linarith
    have hh := hw _ _ _ (F4 a) hd.ne hz ht
    change jet H w 0=0 ∧ jet H w 1=0 ∧ jet H w 2<0
    rw [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)]
    simpa using mul_neg_of_pos_of_neg (pref_pos w 2 ht) hd
  have hg := (hv.self_of_nhds h he hn).2.2
  filter_upwards [continuousAt_fst.eventually hv,(hW 1).continuousAt.eventually_mem (Iio_mem_nhds hg),
    ha.continuousAt.eventually (Signed.physical H)] with z hv hg hh hr ht he hn
  obtain ⟨w,r⟩ := z
  obtain ⟨h₀,h₁,_⟩ := hv ht he hn
  have hx := Ascend.FlatSheet.divided F w r
  have hy := Ascend.FlatSheet.divided G w r
  change F (w,r)=F (w,0)+r*G (w,r) at hx
  rw [hy,h₀,h₁,zero_add,zero_add] at hx
  have hδ := hh hr ((field_eval _ _).trans he)
  change displacement w r=r*F (w,r) at hδ
  rw [hδ,hx]
  exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr hg))

end Chambers.Hopf