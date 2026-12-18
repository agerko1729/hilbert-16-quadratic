import Lens261

/-! A closed lens whose walls are joined by a regular orbit traps
every other orbit entering it. It cannot cut a directed circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ridge
open FourCycles (Frame)

variable {B : Frame} {f : Coeff} {z : ℝ → Space} {s c : ℝ}

structure Trap (G : Lens B f) (z : ℝ → Space) (s c : ℝ) : Prop where
  flow : Trajectory f z
  span : s ≤ c
  arc : ∀ t ∈ Icc s c, z t ∈ G.region
  locate : ∀ p ∈ G.region, G.wall p → ∃ t ∈ Icc s c, z t = p
  last : ∀ᶠ t in 𝓝[>] c, z t ∈ G.region

namespace Trap
variable {G : Lens B f} (h : Trap G z s c) {x : ℝ → Space} {a b : ℝ}

include h

theorem advance (hx : Trajectory f x) (ha : x a ∈ G.region) :
    ∀ᶠ t in 𝓝[>] a, x t ∈ G.region := by
  by_cases hw : G.wall (x a)
  swap; exact G.off_wall hx ha hw
  obtain ⟨t,ht,hx'⟩ := h.locate _ ha hw
  have he : x = fun r => z (r + (t-a)) :=
    hx.unique (h.flow.shift _) (s:=a) (by simpa using hx'.symm)
  have hh : ∀ᶠ r in 𝓝[>] t, z r ∈ G.region := by
    rcases ht.2.eq_or_lt with he|he
    · rw [he]; exact h.last
    filter_upwards [Ioo_mem_nhdsGT he] with r hr
    exact h.arc r ⟨ht.1.trans hr.1.le,hr.2.le⟩
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  change t < u at hu
  filter_upwards [Ioo_mem_nhdsGT (show a < u - (t-a) by linarith)] with r hr
  rw [he]
  exact hu' ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem stays (hx : Trajectory f x) (ha : x a ∈ G.region) (hab : a ≤ b) :
    x b ∈ G.region := by
  have hc := (G.closed.preimage hx.cont).inter (isClosed_Icc (a:=a) (b:=b))
  exact hc.Icc_subset_of_forall_mem_nhdsWithin ha (fun t ht => h.advance hx ht.1) ⟨hab,le_rfl⟩

variable {N : Network f} {A C : Space}

theorem all (hx : N.Track A C x) (ha : A ∈ G.region) (t : ℝ) : x t ∈ G.region := by
  have he := (N.isSaddle hx.left).2.1
  have hn : ¬G.wall A := by
    intro hw
    obtain ⟨r,_,hr⟩ := h.locate _ ha hw
    exact h.flow.moving r (hr.symm ▸ he)
  obtain ⟨r,hr,hr'⟩ :=
    ((hx.start.eventually (G.knot_near ha hn he)).and (eventually_le_atBot t)).exists
  exact h.stays hx.orbit (hr (hx.orbit.mem r)) hr'

theorem circuit (hz : N.Track A C z) (t : ℝ) : z t ∈ G.region := by
  have he : C ∈ G.region := G.closed.mem_of_tendsto hz.stop ((eventually_ge_atTop c).mono
    (fun _ hc => h.stays hz.orbit (h.arc c ⟨h.span,le_rfl⟩) hc))
  have hp : A ∈ G.region := N.propagate (P:=fun p => p ∈ G.region)
    (fun _ _ _ e ha => G.closed.mem_of_tendsto e.stop (Eventually.of_forall (h.all e ha)))
    hz.right he hz.left
  exact h.all hz hp t

end Trap
end Chambers.Ridge
