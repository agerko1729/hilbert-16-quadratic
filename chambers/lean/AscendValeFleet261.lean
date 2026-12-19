import AscendValeDock261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

variable {f : Coeff} {b : Bool}

structure Fleet (f : Coeff) (b : Bool) (p : Params) extends Parcel where
  here : chart=p
  atV : src=vertex p
  docked : ∀ n,code (v n)∈dock f b

theorem Gate.fleet (h : Gate f b p) : Nonempty (Fleet f b p) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h.enters
  let u := fun n => form (z n)
  have hu (n : ℕ) : Win (u n) := (hz n).2.1
  choose a hs H using fun n => (hu n).2.2
  let t := fun n => Classical.choice (H n)
  have he := (model_cont (v:=code p) h.toMark.toArea.toIndex).tendsto.comp ht
  obtain ⟨m,φ,hφ,hm⟩ := mark_sequence h.toMark.toArea he (fun n => (t n).low.zero)
  let r : Parcel := ⟨p,m,h.toMark.toArea,u ∘ φ,a ∘ φ,ht.comp hφ.tendsto_atTop,hm,
    fun n => (hu (φ n)).1,fun n => t (φ n),fun n => hs (φ n)⟩
  have hv := h.toMark.toArea.same r.zero h.toMark.zero r.upper h.toMark.toArea.pos r.positive.le h.toMark.positive.le
  exact ⟨⟨r,rfl,hv,fun n => hz (φ n)⟩⟩

def Fleet.trim (g : Fleet f b p) (φ : ℕ → ℕ) (hs : StrictMono φ) : Fleet f b p :=
  ⟨g.toParcel.subseq φ hs,g.here,g.atV,fun n => g.docked (φ n)⟩

theorem Gate.cleared {x : U} (hj : JoinedIn U x.val (-f)) (h : Gate f b p)
    (hm : Hopf.first (model p) (vertex p)=0) (hs : Focused.strength p=5) (hc : Clear p) :
    ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨u⟩ := h.fleet
  apply Bautin.attached_of_reach (h.toMark.cleared hm hs hc.1 hc.2)
  have ht := u.toParcel.lands.fst_nhds.neg.prodMk_nhds u.marks
  rw [u.here,u.atV] at ht
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun n => ⟨backward (u.nests n) (u.members n) (u.sink n),
    hj.trans (flipped_path _ (u.docked n).1)⟩

def Tight (p : Params) :=
  ∀ u : Parcel, u.chart=p → ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (c : ℝ), u.LimitRoot c ∧
    Tendsto (fun n => (u.nests (φ n)).c) Peak.tail (𝓝 c)
theorem positive_tight (h : 0<p.q) : Tight p := fun u he => u.mid_tight (he.symm ▸ h)

structure Harbor (f : Coeff) (b : Bool) (p : Params) extends Fleet f b p where
  c : ℝ
  root : c=0 ∨ Cross p (vertex p) c
  paths : Tendsto (fun n => (nests n).c) Peak.tail (𝓝 c)

theorem Gate.arrive (h : Gate f b p) (hq : Tight p) : Nonempty (Harbor f b p) := by
  obtain ⟨u⟩ := h.fleet
  obtain ⟨φ,hφ,c,hr,ht⟩ := hq u.toParcel u.here
  rcases hr with ⟨hh,_⟩|hh
  · exact ⟨⟨u.trim φ hφ,c,.inl hh,ht⟩⟩
  rw [u.here,u.atV] at hh
  exact ⟨⟨u.trim φ hφ,c,.inr hh,ht⟩⟩

theorem Harbor.regular (u : Harbor f b p) (h : Mark p) (hg : 0<Shelf.grade p) :
    Cross p (vertex p) u.c := by
  have ht : u.chart.field.trace u.src=0 := by rw [u.here,u.atV];exact h.weak
  have hr : u.toFleet.toParcel.LimitRoot u.c := by
    rcases u.root with hh|hh
    · exact .inl ⟨hh,ht⟩
    right;rw [u.here,u.atV];exact hh
  have hv : Hopf.first (model u.chart) u.src≠0 := by rw [u.here,u.atV];exact ((grade_pos h).mp hg).ne'
  have hh := u.toFleet.toParcel.survives ht hr u.paths hv
  rw [u.here,u.atV] at hh
  exact hh

end Chambers.Ascend.Basin.Vale
