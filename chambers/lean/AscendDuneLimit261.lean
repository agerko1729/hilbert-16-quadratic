import AscendDuneRails261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

theorem keeps {G : Orbit} {p : Params} {r : ℝ} (h : Sun p) (hu : Pure (model p)) (he : p.field.eval m=0) (hy : 0<m.2)
    (hp : p.field.PeriodicOrbit G) (hm : launch m r∈G) : Surrounds G m := by
  obtain ⟨z,hz,hs⟩ := Basin.encloses hp
  rcases (station h hz).1.lt_or_gt with hx|hx
  swap
  · exact h.upper_eq hu hy he hx hz ▸ hs
  let u := p.flipConjugacy h.pos.ne'
  have hpos : 0<(u.map z).2 := div_pos (neg_pos.mpr hx) h.pos
  have ht := upper_orbit (u.periodic hp) (Conjugacy.surrounds_map u.map hs) (u.equilibrium hz) hpos
  have hneg := ht (mem_image_of_mem _ hm)
  change 0< -(launch m r).2/p.A at hneg
  simp only [launch,Prod.snd_add,add_zero] at hneg
  exact (hneg.not_ge (div_neg_of_neg_of_pos (neg_neg_of_pos hy) h.pos).le).elim

theorem limit_cross {ι : Type*} {l : Ultrafilter ι} {p : Params}
    {q : ι → Params} {a : ι → Plane} {v : ι → ℝ}
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p))) (hm : Tendsto a l (𝓝 m))
    (h : Sun p) (hu : Pure (model p)) (hh : ¬circuit (model p))
    (he : p.field.eval m=0) (hy : 0<m.2) (hr : ∀ᶠ i in (l:Filter ι), Cross (q i) (a i) (v i)) :
    ∃ r, Tendsto v l (𝓝 r) ∧ ((r=0 ∧ p.field.trace m=0) ∨ Cross p m r) := by
  have hs : SimpleZeros (model p) := fun x hx => (hu x hx).ne'
  have hG : ∀ᶠ i in (l:Filter ι), ∃ G, (field (model (q i))).PeriodicOrbit G ∧
      launch (a i) (v i)∈G ∧ Lift.up '' G⊆univ :=
    hr.mono fun i hi=>⟨_,hi.periodic,hi.launch_mem,subset_univ _⟩
  obtain ⟨x,hx,hk⟩ := Limit.periodic_within isClosed_univ hf hs h.infinity
    (by rintro ⟨N,_⟩;exact hh (Duets.real_circuit N)) hG
  let r := x.1-m.1
  have ht : Tendsto v l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub hm.fst_nhds
  have hpos := ge_of_tendsto ht (hr.mono fun _ hi=>hi.ray.pos.le)
  have hy' : x.2=m.2 := tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch m r=x := by ext <;> simp [launch,r,hy']
  refine ⟨r,ht,?_⟩
  rcases hk with ⟨hk,htr⟩|⟨G,hG,hxG⟩
  · have hz := h.upper_eq hu hy he (hy'.symm ▸ hy) ((evalu p x).trans hk)
    exact .inl ⟨by simp [r,hz],(trace p m).trans (hz ▸ htr)⟩
  rw [model_field] at hG
  have hz := keeps h hu he hy hG (ha.symm ▸ hxG)
  have hp : 0<r := by
    rcases hpos.eq_or_lt with e|e
    swap
    · exact e
    rw [←e] at ha
    have ha' : x=m := by simpa [launch,show ((0,0):Plane)=0 from rfl] using ha.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0; rw [hv,ha',he])).elim
  exact .inr ⟨he,hy,disk_return hG hz he (horiz p) hp (ha.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    periodic_fixed hG hz he (horiz p) hp (ha.symm ▸ hxG)⟩


end Chambers.Ascend.Dune
