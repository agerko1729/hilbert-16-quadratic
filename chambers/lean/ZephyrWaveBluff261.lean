import ZephyrWaveHill261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
open Dike (Grid)
open Stream.Rill.Sill (trim trim_frame)
variable {b:Grid c}
theorem Approach.stone (h:Approach f b e u x):NearStone f (Stream.Rill.body c u) x:=by
  have hc:Continuous (fun z:Base×ℝ=>(Stream.Rill.frame c z.1,z.2)):=((frame_reg c).continuous.comp continuous_fst).prodMk continuous_snd
  intro hn
  rw [record] at hn
  obtain ⟨z,⟨m,w,_⟩,hz⟩:=(h.and_eventually ((hc.continuousAt (x:=(u,x))).eventually hn)).exists
  exact hz ⟨m,w⟩
theorem Approach.soft (h:Approach f b e u x) (w:Sun (Stream.Rill.body c u)):Soft (Stream.Rill.body c u) b.T e:=by
  intro y hy
  rw [←wall_eq w]
  by_contra! hn
  have hc:Continuous (fun z:Base×ℝ=>value c b.T e (z.1,y)):=(smooth_val ..).comp (continuous_fst.prodMk continuous_const)
  obtain ⟨z,⟨m,a,_,_,he⟩,hz⟩:=(h.and_eventually ((hc.continuousAt (x:=(u,x))).eventually_lt_const hn)).exists
  rw [wall_eq a.toSun] at hz
  exact hz.not_ge (he _ hy)
theorem Approach.valid (h:Approach f b e u x) (w:Peak (Stream.Rill.body c u)):b.Valid (Stream.Rill.body c u):=by
  rw [b.valid_eq (d:=Stream.Rill.body c u) rfl rfl,read_body w.toSun]
  have hh (ℓ:ℝ) (hl:ℓ=0∨ℓ=b.τ):b.fee ℓ u≤0:=by
    have hc:= (b.reg w rfl ℓ).continuousAt
    rw [read_body w.toSun] at hc
    by_contra! hn
    obtain ⟨z,⟨m,a,_,ha,_⟩,hz⟩:=(h.and_eventually (continuousAt_fst.eventually (hc.eventually_const_lt hn))).exists
    rw [b.valid_eq (d:=Stream.Rill.body c z.1) rfl rfl,read_body a.toSun] at ha
    rcases hl with rfl|rfl
    · exact hz.not_ge ha.1
    exact hz.not_ge ha.2
  exact ⟨hh _ (.inl rfl),hh _ (.inr rfl)⟩
theorem summit (hu:u∈closure (hill f b e)) (hl:c.A≤u.1):
    ∃m x,Approach f b e u x∧Bay (Stream.Rill.body c u) m∧Basin.Area (Stream.Rill.body c u)∧
    ((x=0∧(Stream.Rill.body c u).field.trace m=0)∨Cross (Stream.Rill.body c u) m x):=by
  obtain ⟨g,hg,ht⟩:=mem_closure_iff_seq_limit.mp hu
  choose r z hz hA hv he using (show ∀n,∃x m,Stone f (Stream.Rill.body c (g n)) m x∧c.A≤(g n).1∧b.Valid (Stream.Rill.body c (g n))∧Soft (Stream.Rill.body c (g n)) b.T e from hg)
  have hw:=sun b.orig.toSun (b.orig.pos.trans_le hl)
  have hS:=Braid.survives ht (fun n=>(hz n).small)
  have hT:Tendsto (fun n=>codeP (Stream.Rill.body c (g n))) atTop (𝓝 (codeP (Stream.Rill.body c u))):=by
    simp only [record]; exact ((frame_reg c).continuous.tendsto u).comp ht
  obtain ⟨m,x,hB,hC,hh⟩:=Braid.tight hw hS (fun n=>(hz n).toSun) (fun n=>(hz n).small) hT (fun n=>(hz n).hit) (fun n=>(hz n).flat.le)
  refine ⟨m,x,?_,hB,hS,hh⟩
  have hh:Continuous (fun z:Shelf.Site×ℝ=>(trim c z.1,z.2)):=by unfold trim;fun_prop
  intro hn
  have hf:Tendsto (fun z:Shelf.Site×ℝ=>(trim c z.1,z.2)) (𝓝 (pt (Stream.Rill.body c u) x)) (𝓝 (u,x)):=by
    simpa only [pt,record,trim_frame] using hh.tendsto (pt (Stream.Rill.body c u) x)
  obtain ⟨_,⟨n,rfl⟩,ha⟩:=((mem_closure_iff_frequently.mp hC).and_eventually (hf.eventually hn)).exists
  simp only [pt,record,trim_frame] at ha
  exact ha ⟨z n,hz n,hA n,hv n,he n⟩
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
