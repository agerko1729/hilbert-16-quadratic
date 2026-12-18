import SctJumpChange261

/-! Uniform travel into the complement of the
    discriminant, including a flat odd contact. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {a : Site→Plane} {v : Site} {x y : ℝ}

def Seed (a : Site→Plane) (v : Site) (x : ℝ) (w : Node):=w=(x,v) ∨ Solo a w.2 w.1
namespace Pivot
variable (k : Pivot a v x)
include k
theorem base {w : Node} (hw : Seed a v x w) : D a w=0 ∧ 0≤dr a w:=by
  rcases hw with rfl|h
  · exact ⟨k.zero,k.sign⟩
  exact ⟨h.zero,h.pos.le⟩
theorem rule (hy : Hit a v y) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (y,((x,v),0)), Seed a v x w.2.1 →
      (w.1<w.2.1.1 → D a (w.1,w.2.1.2)≤0) ∧ (w.2.1.1<w.1 → 0≤D a (w.1,w.2.1.2)) :=by
  have hc : ContinuousAt (fun w : ℝ×(Node×ℝ)=>((w.2.1.1,w.1),w.2.1.2)) (y,((x,v),0)):=by fun_prop
  have ht : ContinuousAt (fun w : ℝ×(Node×ℝ)=>w.1) (y,((x,v),0)):=by fun_prop
  filter_upwards [hc.eventually (k.frame.around k.hit hy),ht.eventually_const_lt hy.ray.pos,ht.eventually (k.beyond hy)]
    with w hh hpos hu hw
  rcases hw with he|h
  · rw [he];exact ⟨k.lower hpos,hu⟩
  exact ⟨fun ht=>(h.left hpos ht).le,fun ht=>(h.right ht hh).le⟩
end Pivot
namespace Guide
variable (g : Guide a v x) (k : Pivot a v x)
def change (w : Node×ℝ) (s : ℝ) := D a (s,g.aim w)-D a (s,w.1.2)
include k
theorem grows (hu : Unit a v x) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (x,((x,v),0)),0<w.2.2 →
    (w.1<w.2.1.1 → g.change w.2 w.1<0) ∧ (w.2.1.1<w.1 → 0<g.change w.2 w.1):=by
  have ha:=(k.frame.at_hit k.hit).eventually_analyticAt
  have hc : ContinuousAt (fun w : ℝ×(Node×ℝ)=>(w.1,g.aim w.2)) (x,((x,v),0)):=
    continuousAt_fst.prodMk (g.analytic.continuousAt.comp (f:=Prod.snd) (x:=(x,((x,v),0))) continuousAt_snd)
  have hb:=hc.tendsto
  simp only [g.aim_zero] at hb
  have hd : ContinuousAt (fun w : ℝ×(Node×ℝ)=>(w.1,w.2.1.2)) (x,((x,v),0)):=by fun_prop
  have he : ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (x,((x,v),0)),0<w.2.2 → 0<deriv (g.change w.2) w.1:=by
    filter_upwards [hb.eventually ha,hd.eventually ha,g.rise k hu] with w ha hb hz ht
    have hx (v) (h : DifferentiableAt ℝ (D a) (w.1,v)) : HasDerivAt (fun y=>D a (y,v)) (dr a (w.1,v)) w.1:=by
      have he:=h.hasFDerivAt.comp_hasDerivAt_of_eq w.1 ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 v)) rfl
      exact he
    rw [show deriv (g.change w.2) w.1=_ from ((hx _ ha.differentiableAt).fun_sub (hx _ hb.differentiableAt)).deriv]
    exact sub_pos.mpr (hz ht)
  obtain ⟨V,hV,W,hW,h⟩:=mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hx,hj⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  have hi:=isOpen_Ioo.mem_nhds hx
  filter_upwards [continuousAt_fst.eventually hi,continuousAt_snd.fst.fst.eventually hi,continuousAt_snd.eventually hW,
    continuousAt_snd.eventually (g.hold hu)] with w hr hx hw hk ht
  have hb (s : ℝ) (hs : s∈Ioo l r) : 0<deriv (g.change w.2) s:=
    h (show (s,w.2)∈V×ˢW from ⟨hj hs,hw⟩) ht
  have hd : StrictMonoOn (g.change w.2) (Ioo l r):=strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t hh=>(differentiableAt_of_deriv_ne_zero (hb t hh).ne').continuousAt.continuousWithinAt)
    (fun t hh=>hb t (interior_subset hh))
  have hz : g.change w.2 w.2.1.1=0:=sub_eq_zero.mpr hk
  exact ⟨fun ht=>(hd hr hx ht).trans_eq hz,fun ht=>hz.symm.trans_lt (hd hx hr ht)⟩
theorem local_free (hu : Unit a v y) :
    ∀ᶠ w : ℝ×(Node×ℝ) in 𝓝 (y,((x,v),0)),0<w.2.2 → Seed a v x w.2.1 → ¬ Unit a (g.aim w.2) w.1:=by
  have ht : ContinuousAt (fun w : ℝ×(Node×ℝ)=>w.1) (y,((x,v),0)):=by fun_prop
  have hs : ContinuousAt (fun w : ℝ×(Node×ℝ)=>w.2.1.1) (y,((x,v),0)):=by fun_prop
  rcases lt_trichotomy y x with hh|hh|hh
  · filter_upwards [k.rule hu.1,g.down k hu hh,ht.eventually_lt hs hh] with w he hd hr hp hw hn
    exact ((hd hp).trans_le ((he hw).1 hr)).ne (sub_eq_zero.mpr hn.1.fix)
  · subst y
    filter_upwards [k.rule hu.1,g.grows k hu,g.rise k hu] with w hr hu hz ht hw hn
    have he : D a (w.1,g.aim w.2)=0:=sub_eq_zero.mpr hn.1.fix
    rcases lt_trichotomy w.1 w.2.1.1 with hl|hl|hl
    · exact (sub_neg.mp ((hu ht).1 hl)).not_ge (he.symm ▸ (hr hw).1 hl)
    · have hj:=hz ht
      rw [hn.2,hl,Prod.mk.eta] at hj
      exact hj.not_ge (k.base hw).2
    exact (sub_pos.mp ((hu ht).2 hl)).not_ge (he.symm ▸ (hr hw).2 hl)
  filter_upwards [k.rule hu.1,g.up k hu hh,hs.eventually_lt ht hh] with w he hd hr hp hw hn
  exact (((he hw).2 hr).trans_lt (hd hp)).ne' (sub_eq_zero.mpr hn.1.fix)

theorem safe : ∀ᶠ w in 𝓝 ((x,v),(0:ℝ)),0<w.2 → Seed a v x w.1 → F (g.aim w)∈U:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra! hn
  have hi:=tendsto_id.mono_left hl
  have ha:=g.analytic.continuousAt.tendsto.mono_left hl
  rw [g.aim_zero] at ha
  have hp : ∀ᶠ w in (l:Filter (Node×ℝ)),0<w.2 ∧ Seed a v x w.1 ∧ ∃ y,Unit a (g.aim w) y:=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn,ha.eventually k.frame.stable] with w hw hu
    push Not at hw
    exact ⟨hw.1,hw.2.1,hu.danger hw.2.2⟩
  obtain ⟨r,hr⟩:=(hp.mono fun _ h=>h.2.2).choice
  obtain ⟨y,hy,hu⟩:=k.frame.compact_unit ha hr
  obtain ⟨_,hh,hx,hn⟩:=((hp.and (hr.and ((hy.prodMk_nhds hi).eventually (g.local_free k hu))))).exists
  exact hn hh.1 hh.2.1 hx
end Guide
end Chambers.Sct.Jump
