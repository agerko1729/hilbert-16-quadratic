/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockPush261
import AscendClockSection261

/-! The return map through the actual mark also has
a regular tube on a moving section when the mark is
weak. The loop construction adapts SectionTransfer. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
variable {p : Params} {a : Base → Plane} {x : ℝ} (v : Raw p a x)

theorem Raw.loop : ∃ L : Loop p.field, L.T = v.T ∧ L.z 0 = v.start := by
  obtain ⟨z,h₀,hT,hd⟩ := v.returns.self_of_nhds
  rw [v.fixed] at hT
  change ∀ t∈Icc 0 _,HasDerivAt z (p.field.eval (z t)) t at hd
  obtain ⟨f,hf,hper,he,_⟩ := Field.extend_closed v.pos (hT.trans h₀.symm) hd
  obtain ⟨m,hm,h'm⟩ := exists_between v.pos
  have h' := he ⟨le_rfl,v.pos.le⟩
  have hn : f m ≠ f 0 := by
    rw [he ⟨hm.le,h'm.le⟩,h']
    exact v.first z h₀ hd _ ⟨hm,h'm⟩
  exact ⟨⟨f,hf,⟨m,0,hn⟩,v.T,v.pos,hper⟩,rfl,h'.trans h₀⟩

include v in
theorem Raw.tangent : fderiv ℝ (sect a) (loc p x) rad=(1,0) := by
  have h : HasDerivAt (fun t => (t,base p)) rad x := (hasDerivAt_id' x).prodMk (hasDerivAt_const x (base p))
  have hc := (v.section_smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x h
  have hz : HasDerivAt (fun t => launch (a (base p)) t) ((1,0):Plane) x := by
    unfold launch
    exact ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0:ℝ))).const_add _
  exact hc.unique hz

include v in
theorem Raw.regular (hp : p.saddleRange) : ∃ m, Regular m p (gapD p a) (loc p x) := by
  obtain ⟨L,hT,hL⟩ := v.loop
  obtain ⟨w⟩ := window v hT hL
  let m : Maps := ⟨w.flow,v.time,sect a⟩
  have hpos : 0<v.T := v.pos
  have ht {t : ℝ} (ht : t∈Icc 0 (m.time (loc p x))) : t∈Icc 0 (3*v.T) :=
    ⟨ht.1,ht.2.trans (show v.T≤3*v.T by linarith)⟩
  refine ⟨m,v.pos,v.section_smooth,v.dtime,v.disp.contDiffAt,w.ode.mono (fun _ h => h.1),w.returns,?_,?_,?_,?_⟩
  · change 0< -wedge (p.field.eval (launch (a (base p)) x)) (fderiv ℝ (sect a) (loc p x) rad)
    rw [v.tangent]
    have he := (Saddle.chart p).ray_up v.zero v.upper v.positive
    simpa [wedge] using he
  · intro t h
    change 0<(w.flow (t,loc p x)).2
    rw [w.agrees t (ht h)]
    obtain ⟨d⟩ := Saddle.arcs_of_positive hp L
      ⟨0,by rw [hL];simpa [Raw.start,sect,loc,launch] using v.upper⟩
    exact d.pos _
  · exact fun t h => w.smooth t (ht h)
  intro t h
  filter_upwards [continuousAt_snd.eventually w.ode,
    continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds (w.in_range (ht h)))] with z hz hh
  exact hz.2 _ hh

end Chambers.Ascend.Joint