import AscendBasinAway261

/-! Uniformly decline the marked middle return
without crossing the affine wall. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable Motion
variable {p : Params} {a : Base → Plane} {x v : ℝ}

def compensator (D : Point → ℝ) (w y : Point) := (y-(col D y w/col D bias w) • bias).2

theorem compensated {D : Point → ℝ} {w y : Point} (h : AnalyticAt ℝ D w)
    (h₀ : col D rad w=0) (h₁ : 0<col D bias w)
    (h₂ : Q D w rad rad=0 → Q D w rad y*col D bias w-col D y w*Q D w rad bias<0) :
    ∃ g : Decline D w y,HasDerivAt (fun t => (g.path (w,t)).2) (compensator D w y) 0 := by
  obtain ⟨c,g,hg⟩ := increase (u:=-rad) (v:=y) h (by simpa [col] using h₀) h₁ (by
    intro he
    simp only [Motion.Q,map_neg,neg_apply,neg_neg] at he ⊢
    have hv := h₂ he
    simp only [Motion.Q] at hv
    linarith only [hv])
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩,?_⟩
  · filter_upwards [g.improves h hg] with z hz ht hs
    have hv := hz ht
    simp only [col,map_neg,neg_le_neg_iff] at hv
    exact hv.trans_lt hs
  · intro z; simp [Fix.path,travel,bias,rad]
  · intro z; simp [Fix.path,travel,bias,rad]
  have he : col D (y+c • -rad) w=col D y w := by
    unfold col at h₀ ⊢
    simp [h₀]
  have hd := g.velocity h h₁.ne'
  rw [he] at hd
  have hc : (y+c • -rad-(col D y w/col D bias w) • bias).2=compensator D w y := by
    simp [compensator,rad]
  rw [←hc]
  exact hd.snd

theorem simple_decline {D : Point → ℝ} {w : Point} (y : Point) (h : AnalyticAt ℝ D w)
    (h₀ : col D rad w<0) :
    ∃ g : Decline D w y,HasDerivAt (fun t => (g.path (w,t)).2) y.2 0 := by
  obtain ⟨g⟩ := fix h y rad h₀.ne
  refine ⟨⟨g.path,g.smooth,g.begins,g.level,?_,?_,?_⟩,?_⟩
  · have hv := (col_reg h rad).continuousAt.eventually_mem (Iio_mem_nhds h₀)
    rw [←g.origin] at hv
    filter_upwards [g.smooth.continuousAt.eventually hv] with z hz _ _
    exact hz
  · intro z; simp [Fix.path,travel,rad]
  · intro z; simp [Fix.path,travel,rad]
  have hc : (y-(col D y w/col D rad w) • rad).2=y.2 := by simp [rad]
  change HasDerivAt (fun t => (g.path (w,t)).2) y.2 0
  rw [←hc]
  exact (g.velocity h h₀.ne).snd

theorem avoid (hp : Area p) (c : Crash p v) (hs : AnalyticAt ℝ a (base p))
    (hc : Cross p (a (base p)) x) (ht : p.field.trace (a (base p))<0)
    (hd : deriv (Confinement.delta p.field (a (base p))) x≤0) (i : Bool) :
    ∃ (y : Point) (g : Decline (gapD p a) (x,base p) y) (d : Base),
      y.2.1<0 ∧ HasDerivAt (fun t => (g.path ((x,base p),t)).2) d 0 ∧ signed i (speed p v d) := by
  let D := gapD p a
  let w := (x,base p)
  rcases hd.eq_or_lt with hd|hd
  · obtain ⟨hD,hr,hb,_⟩ := action (hp.mode hc ht hd.le) rfl hs hc ht hd
    obtain ⟨y,hy,hv,hq⟩ := cone hp c hs hc ht hd i
    obtain ⟨g,hg⟩ := compensated hD hr hb hq
    refine ⟨y,g,_,hy,hg,?_⟩
    have he : speed p v (compensator D w y)*col D bias w=speed p v y.2*col D bias w-v^2*col D y w := by
      rw [compensator,sub_eq_add_neg,←neg_smul,speed_line,speed_bias]
      have hh : col D bias w≠0 := hb.ne'
      field_simp;ring
    rw [←he] at hv
    cases i
    · exact neg_of_mul_neg_left hv hb.le
    exact pos_of_mul_pos_left hv hb.le
  have hD : AnalyticAt ℝ D w := (regular_ray (fit_reg p).contDiffAt.analyticAt hs hc.ray hc.zero).1
  have hr : col D rad w<0 := (radial hD.differentiableAt).symm.trans_lt hd
  let Y := Joint.pure p
  let b : ℝ := if i then 1 else -1
  let s := (b-speed p v Y.2)/v^2
  let y := Y+s • bias
  obtain ⟨g,hg⟩ := simple_decline y hD hr
  refine ⟨y,g,_,by simpa [y,Y,bias,Joint.pure] using hp.decrease,hg,?_⟩
  have he : speed p v y.2=b := by
    unfold y
    rw [speed_line,speed_bias]
    unfold s
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 c.low.ne')]
    ring
  rw [he]
  cases i <;> norm_num [b,signed]

end Chambers.Ascend.Basin
