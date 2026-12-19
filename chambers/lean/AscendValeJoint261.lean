import AscendValeTouch261
import AscendValeShrink261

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

open Peak (tail tail_le)
variable {f : Coeff} {b : Bool}

theorem Touch.trials (hs : Touch f b p) (h : Gate f b p) :
    ∃ t : Fleet f b p,Tendsto (fun n=>(t.nests n).r-(t.nests n).c) atTop (𝓝 0) := by
  obtain ⟨z,hz,hv'⟩ := mem_closure_iff_seq_limit.mp hs
  have ht := hv'.fst_nhds
  let u := fun n => form (z n).1
  have hu (n : ℕ) : Win (u n) := (hz n).1.2.1
  choose a hs t he' using (fun n => (hz n).2)
  have he := (model_cont (v:=code p) h.toMark.toArea.toIndex).tendsto.comp ht
  obtain ⟨m,φ,hφ,hm⟩ := mark_sequence h.toMark.toArea he (fun n => (t n).low.zero)
  let r : Parcel := ⟨p,m,h.toMark.toArea,u ∘ φ,a ∘ φ,ht.comp hφ.tendsto_atTop,hm,
    fun n => (hu (φ n)).1,fun n => t (φ n),fun n => hs (φ n)⟩
  have hv := h.toMark.toArea.same r.zero h.toMark.zero r.upper h.toMark.toArea.pos r.positive.le h.toMark.positive.le
  exact ⟨⟨r,rfl,hv,fun n => (hz (φ n)).1⟩,
    (hv'.snd_nhds.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => (he' (φ n)).symm)⟩


theorem Harbor.arrives (u : Harbor f b p) (h : Gate f b p)
    (hr : Tendsto (fun n => (u.nests n).r) tail (𝓝 u.c)) : Fold f b p ∨ Septic p := by
  rcases u.root with he|hc
  · have ha : Mark u.chart := u.here.symm ▸ h.toMark
    have hm : u.src=vertex u.chart := by rw [u.here,u.atV]
    have ht := Parcel.collapse u.toFleet.toParcel ha hm (he ▸ u.paths) (he ▸ hr)
    exact .inr (u.here ▸ ht)
  left
  refine ⟨h,u,hc,le_antisymm (u.falls hc) ?_⟩
  have ht := u.toFleet.toParcel.tail_lands
  rw [u.here,u.atV] at ht
  rw [←pace_eq hc.zero hc.ray]
  apply ge_of_tendsto ((pace_cont hc.zero hc.ray).tendsto.comp (ht.prodMk_nhds hr))
  apply Eventually.of_forall;intro n
  change 0≤pace ((model (u.v n),u.a n),(u.nests n).r)
  rw [pace_eq (u.nests n).high.zero (u.nests n).high.ray]
  exact (slopes (u.nests n) (u.members n) (u.sink n)).2.2.le

theorem Touch.classify (hs : Touch f b p) (h : Gate f b p) (hv : Tight p) :
    Fold f b p ∨ Septic p := by
  obtain ⟨u,ht⟩ := hs.trials h
  obtain ⟨φ,hφ,c,hc,hl⟩ := hv u.toParcel u.here
  have hy : c=0 ∨ Cross p (vertex p) c := by
    rcases hc with ⟨hc,_⟩|hc
    · exact .inl hc
    rw [u.here,u.atV] at hc
    exact .inr hc
  let w : Harbor f b p := ⟨u.trim φ hφ,c,hy,hl⟩
  apply w.arrives h
  have hi := ((ht.comp hφ.tendsto_atTop).mono_left tail_le).add hl
  change Tendsto (fun n => (u.nests (φ n)).r) tail (𝓝 c)
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using hi

def tiles (f : Coeff) (b : Bool) (A : Set Plane) (L : ℝ) : Set Patch :=
  {z | z∈strip f b A L ∧ Fold f b (form z)}

theorem tile_subset {A : Set Plane} {L : ℝ} : tiles f b A L⊆channel f b A L :=
  fun _ hz => ⟨hz.1,hz.2.contact⟩

theorem Board.tiled {A : Set Plane} {L : ℝ} (g : Board A L) : IsCompact (closure (tiles f b A L)) :=
  g.bound.of_isClosed_subset isClosed_closure (closure_mono tile_subset)

theorem Board.touch {A : Set Plane} {L : ℝ} {v : Patch} (g : Board A L)
    (hv : v∈closure (tiles f b A L)) : v∈strip f b A L ∧ Touch f b (form v) := by
  have he : IsClosed {u : Patch | Touch f b (form u)} :=
    isClosed_closure.preimage (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  exact ⟨g.retains (closure_mono tile_subset hv),closure_minimal (fun _ h => h.2.touched) he hv⟩

end Chambers.Ascend.Basin.Vale
