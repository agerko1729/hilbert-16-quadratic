import BautinFront261

/-! Any actual directed saddle circuit produces a measured arc
of the opposite order-three profile. At fixed angular gap there
is at most one circuit parameter. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Wide
open Sky
variable {q c b : ℝ} (h : Wide q c) (u : Flight (opposite q c).flipped)

def graph (b : ℝ) (x : ℝ) := read q b (u.tangent (x/A q))

include h

theorem arc (he : gap q c=b*(1-b)) (hb : 1/2<b) (ht : b<1) :
    BautinMixed.Arc h.profile b (graph u b) := by
  have ha : 0<A q := h.hp.1
  have hq := h.positive
  have hk := sub_pos.mpr h.upper
  have hn := sub_pos.mpr ht
  let f := graph u b
  have hr (z) : move q b (f z)=u.tangent (z/A q) := (h.cancel ht _).1
  have hx (z : ℝ) (hz : 0<z) : 0<BautinMixed.D h.profile b z (f z) := by
    have hd := h.den (b:=b) (f z) _ (div_pos hz ha)
    rw [mul_div_cancel₀ _ ha.ne',hr] at hd
    exact (div_pos_iff_of_pos_right (by positivity)).mp (hd ▸ u.normal_pos (div_pos hz ha))
  have hc : Continuous (read q b) := by unfold read;fun_prop
  refine ⟨hb,ht,?_,?_,hx,?_⟩
  · have ht' : Tendsto (fun x : ℝ => x/A q) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa only [zero_div,id_eq] using ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).div_const (A q))
      exact eventually_mem_nhdsWithin.mono (fun _ he => div_pos he ha)
    have hl := (hc.tendsto _).comp ((u.end_low (h.initial he)).comp ht')
    rw [(h.cancel ht _).2] at hl
    exact hl
  · have ht' : Tendsto (fun x : ℝ => x/A q) atTop atTop := by
      refine tendsto_atTop.2 fun B => ?_
      filter_upwards [eventually_ge_atTop (B*A q)] with x hx
      exact (le_div_iff₀ ha).mpr hx
    have hl := (hc.tendsto _).comp (u.end_high.comp ht')
    rw [h.terminal he hb u,(h.cancel ht _).2] at hl
    exact hl
  intro z hz
  have hy := div_pos hz ha
  have hd := (u.slope_rate hy).comp z ((hasDerivAt_id' z).div_const (A q))
  have hh := (((hd.const_mul ((1-q)*(1+2*q))).sub_const q).div_const (1-b))
  apply hh.congr_deriv
  rw [←hr,h.num he,h.den _ _ hy,mul_div_cancel₀ _ ha.ne']
  have hD := (hx z hz).ne'
  change _ =(1-q)*BautinMixed.E h.profile b z (f z)/(z*BautinMixed.D h.profile b z (f z))
  field_simp

theorem small (hu : Nonempty (Flight (opposite q c).flipped)) : gap q c<1/4 := by
  obtain ⟨u⟩ := hu
  obtain ⟨_,ha,hb,_⟩ := u.north.shape (sub_pos.mpr h.upper) h.endneg
  change (1-q)*(slope u.b)^2-slope u.b=(opposite q c).C at ha
  change 2*(1-q)*slope u.b<1 at hb
  have hd : 0<1+4*(1-q)*(opposite q c).C := by
    rw [←ha]
    linarith only [sq_pos_of_pos (sub_pos.mpr hb)]
  linarith only [h.contrast,mul_pos (sq_pos_of_pos h.lower) hd]

omit h in
theorem gap_exists {w : ℝ} (hw : 0<w) (hn : w<1/4) : ∃ b : ℝ, 1/2<b ∧ b<1 ∧ w=b*(1-b) := by
  have hd : 0<1-4*w := by linarith
  have he := Real.sq_sqrt hd.le
  have hv := Real.sqrt_pos.mpr hd
  refine ⟨(1+Real.sqrt (1-4*w))/2,by linarith,by nlinarith,by linarith only [he]⟩

theorem unique (hf : Pure (model (opposite q c))) (hc : circuit (model (opposite q c))) :
    gap q c<1/4 ∧ 7/10<q ∧ q<19/20 ∧
    ∀ q' c', Wide q' c' → gap q' c'=gap q c →
      Pure (model (opposite q' c')) → circuit (model (opposite q' c')) → q'=q := by
  obtain ⟨u⟩ := h.mirror hf hc
  have hg := h.small ⟨u⟩
  obtain ⟨b,hb,ht,he⟩ := gap_exists h.pos hg
  have ha := h.arc u he hb ht
  obtain ⟨hl,hr⟩ := BautinArc.window h.shape ha
  refine ⟨hg,hl,hr,fun _ _ h' he' hf' hc' => ?_⟩
  obtain ⟨u'⟩ := h'.mirror hf' hc'
  exact BautinWall.unique h'.shape h.shape (h'.arc u' (he'.trans he) hb ht) ha
end Chambers.Bautin.Wide
