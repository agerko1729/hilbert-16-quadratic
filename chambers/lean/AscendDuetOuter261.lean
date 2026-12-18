import AscendDuetPulse261
import AscendDuetForever261

/-! The outer displacement is negative in the limit of
    paired sinks. The weak limit may have no orbits. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles One.Stable
open Bautin (model)
open Fence.Port (Pair)
variable {p : Params} {m : Plane} {b : Positive.Profile}

def Twin (p : Params) (m : Plane) := ∃b,Banks p b m ∧ p.field.trace m<0 ∧ Nonempty (Pair p m)
def PairedAt (p : Params) := ∃m,Twin p m

theorem Twin.well (h : Twin p m) : Well p m := h.choose_spec.1.toWell
theorem Twin.live (h : Twin p m) (hb : Carry p) : model p∈U :=
  h.choose_spec.1.valid h.choose_spec.2.1 h.choose_spec.2.2.some hb

theorem Banks.collar (h : Banks p b m) {ι : Type*} {l : Ultrafilter ι}
    {v : ι → Base} {a : ι → Plane} (hv : Tendsto v (l:Filter ι) (𝓝 (base p)))
    (hc : ∀i, Twin (fit p (v i)) (a i)) :
    ∃R,0<R ∧ Stem p m R ∧ Free p m R ∧ D p m R<0 := by
  have hh := (fit_cont p).continuousAt.tendsto.comp hv
  have ha := track h.toWell hh (Eventually.of_forall fun i => (hc i).well)
  have hw := hv.prodMk_nhds ha
  let d i := (hc i).choose_spec.2.2.some
  obtain ⟨x,hx,hx'⟩ := h.still.limit hh ha (Eventually.of_forall fun i => (d i).right)
  obtain ⟨R,hr,hs,hu,hd⟩ := h.still.collar ⟨x,hx'⟩
  refine ⟨R,hr,hs,hu,lt_of_le_of_ne ?_ hd⟩
  have hb : ∀ᶠ n in (l:Filter ι),Span (fit p (v n)) (a n) (d n).hi R := by
    rcases hx' with ht|ht
    · filter_upwards [hw.eventually (hs.weak h.toWell ht.2)] with n hn
      exact (hn (d n).right.zero).part (d n).right.ray.pos
    have hy := ht.ray.pos
    filter_upwards [hw.eventually ((hs.part (half_pos hy)).near h.zero).2,
      hx.eventually (Ioi_mem_nhds (half_lt_self hy))] with n hn hu y hy
    exact hn y ⟨hu.le.trans hy.1,hy.2⟩
  have he := ((hs.part hr).near h.zero).1 R ⟨le_rfl,le_rfl⟩
  apply le_of_tendsto (he.tendsto.comp hw)
  filter_upwards [hw.eventually (h.still.cut hr hu),hb] with n hn ht
  exact ((hc n).choose_spec.1.after (hc n).choose_spec.2.1 (d n) (hn _ (d n).right) ht).le

theorem Core.twin (h : Core p m) : Twin p m := by
  obtain ⟨b,hb,hd,⟨s⟩⟩ := h.route
  exact ⟨b,⟨hb.toCold.upper hd h.mark h.high,hb.toCold,hb.below,
    band h.toLargerSide hb.repr hb.bound,h.cool.le⟩,h.cool,h.toData.pair⟩

end Chambers.Ascend.Duets
