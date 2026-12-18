import DuplexReverse261
import OvalZoom261

/-! All marked radii stay in a compact part of the section
near two regular zeros when the marked trace is nonzero.
The opposite trace may vanish. The ultrafilter argument
adapts AscendTightMark261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Parity
open FourCycles (launch Surrounds)
open FourCycles.Confinement (HasRay disk_return periodic_fixed)
open Offset (Raw)
variable {p : Raw} {m n : Plane} {r : ℝ}
abbrev mapD (f : Coeff) (m : Plane) := FourCycles.Confinement.delta (field f) m
abbrev hits (f : Coeff) (m : Plane) := Ascend.hits (field f) m

theorem horiz (p : Raw) : (field p.make).T (1,0)=0 := by
  simp [field,Raw.make,FourCycles.Field.T,FourCycles.Field.quad,FourCycles.Poly.quad,FourCycles.Poly.eval]
theorem marked (h : Ends p m n) {G} (hG : (field p.make).PeriodicOrbit G)
    (hr : launch m r∈G) : Surrounds G m := by
  rcases h.surrounds hG with hs|hs
  · exact hs
  have hh := ((side hG hs).resolve_left (fun e => h.low.not_gt e.1)).2 _ hr
  simp only [launch,Prod.snd_add,add_zero] at hh
  exact (h.high.not_gt hh).elim

theorem point {f : Coeff} (he : vel f m=0) (hx : r∈hits f m) :
    ∃ G, (field f).PeriodicOrbit G ∧ launch m r∈G := by
  obtain ⟨G,hG,hR⟩ := hx.1.orbit ((field_eval _ _).trans he) (sub_eq_zero.mp hx.2)
  have ha : launch m r∈G∩FourCycles.markRay m := hG.symm ▸ mem_singleton _
  exact ⟨G,hR.periodic,ha.1⟩

theorem good (h : Ends p m n) (hr : r∈hits p.make m) : m∈(field p.make).good := by
  obtain ⟨G,hG,hp⟩ := point h.top hr
  have hs := marked h hG hp
  obtain ⟨z,hz,hu,⟨T,hT,hp'⟩,rfl⟩ := hG
  exact FourCycles.enclosed_good (L:=⟨z,hz,hu,T,hT,hp'⟩) hs ((field_eval _ _).trans h.top)

theorem carries (h : Ends p m n) : Carries p m ↔ (hits p.make m).Nonempty := by
  open FourCycles Confinement One.Stable in
  constructor
  · intro hx
    obtain ⟨G,hg,hs⟩ := carries_iff.mp hx
    obtain ⟨u,_,hr,hu⟩ := launches hg hs
    have hv := (field_eval _ _).trans h.top
    exact ⟨u true,disk_return hg hs hv (horiz p) hr (hu true) _ ⟨hr,le_rfl⟩,
      sub_eq_zero.mpr (periodic_fixed hg hs hv (horiz p) hr (hu true))⟩
  rintro ⟨r,hr⟩
  obtain ⟨G,hg,hs⟩ := point h.top hr
  exact carries_iff.mpr ⟨G,hg,marked h hg hs⟩

theorem limit {q : ℕ → Coeff} {u : ℕ → ℝ} {l : Ultrafilter ℕ}
    (h : Ends p m n) (ht : tr p.make m≠0) (hf : Tendsto q l (𝓝 p.make))
    (he : ∀ i,vel (q i) m=0) (ha : ∀ i,u i∈hits (q i) m) :
    ∃r∈hits p.make m,Tendsto u l (𝓝 r) := by
  obtain ⟨x,hx,hk⟩ := Limit.periodic_point hf h.simple h.toOval.infinity h.free
    (Eventually.of_forall (fun i => point (he i) (ha i)))
  let r := x.1-m.1
  have hu : Tendsto u l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub_const m.1
  have hr := ge_of_tendsto hu (Eventually.of_forall (fun i => (ha i).1.pos.le))
  have hy : x.2=m.2 := by symm;simpa [launch] using hx.snd_nhds
  have hz : launch m r=x := by ext <;> simp [launch,r,hy]
  rcases hk with ⟨hk,hh⟩|⟨G,hG,hxG⟩
  · exact (ht ((h.upper x (hy.symm ▸ h.high.le) hk) ▸ hh)).elim
  have hv := (field_eval _ _).trans h.top
  have hs := marked h hG (hz.symm ▸ hxG)
  have hp : 0<r := by
    rcases hr.eq_or_lt with a|a
    swap
    · exact a
    rw [←a] at hz
    have ha' : x=m := by simpa [launch,show ((0,0):Plane)=0 from rfl] using hz.symm
    obtain ⟨z,hd,hn,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,he'⟩ := hxG
    have hk := (show FourCycles.Loop (field p.make) from ⟨z,hd,hn,T,hT,hper⟩).regular t
    exact (hk (by change (field p.make).eval (z t)=0; rw [he',ha',hv])).elim
  exact ⟨r,⟨disk_return hG hs hv (horiz p) hp (hz.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    sub_eq_zero.mpr (periodic_fixed hG hs hv (horiz p) hp (hz.symm ▸ hxG))⟩,hu⟩

theorem trap (h : Ends p m n) (ht : tr p.make m≠0) {S : Set ℝ}
    (hs : IsOpen S) (hv : hits p.make m ⊆ S) :
    ∀ᶠ g in 𝓝 p.make,vel g m=0 → hits g m⊆S := by
  let W := {g | vel g m=0 ∧ ∃r∈hits g m,r∉S}
  have he : p.make∉closure W := by
    intro he
    obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp he
    choose u hu hv' using fun i => (hg i).2
    let l : Ultrafilter ℕ := Ultrafilter.of atTop
    obtain ⟨r,hr,he⟩ := limit h ht (l:=l) (hg'.mono_left (Ultrafilter.of_le _)) (fun i => (hg i).1) hu
    obtain ⟨i,hi⟩ := (he.eventually (hs.mem_nhds (hv hr))).exists
    exact hv' i hi
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with g hh hv' x hx
  by_contra hk
  exact hh (subset_closure ⟨hv',x,hx,hk⟩)
end Chambers.Fence.Parity