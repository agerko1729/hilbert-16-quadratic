import AscendDuneKnitSlope261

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
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Knit
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth coeff)
open FlatSheet (divided)
variable {L R:ℝ}

variable {Y:Row→ℝ} {q:Key} {r:ℝ}

def Up (Y:Row→ℝ) (u:Row):=0<fderiv ℝ (rail Y) u needle ∧ DifferentiableAt ℝ (rail Y) u ∧ DifferentiableAt ℝ Y u
def Window (Y:Row→ℝ) (q:Key) (s t R:ℝ):=∀u∈Icc s t,∀x∈Icc 0 R,Up Y (tilt q u,x)
def gapH (Y:Row→ℝ) (q:Key) (s t x:ℝ):=raise Y (tilt q t,x)-raise Y (tilt q s,x)
theorem Window.inc (h:Window Y q s t R) (ht:s<t) (hx:x∈Icc 0 R):
    rail Y (tilt q s,x)<rail Y (tilt q t,x):=by
  let g:=fun t=>rail Y (shift (q,x) t)
  have hd (r:ℝ) (hr:r∈Icc s t):0<deriv g r:=
    (needle_D (q,x) r (h _ hr _ hx).2.1).deriv.trans_gt (h _ hr _ hx).1
  exact strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun _ hu=>(differentiableAt_of_deriv_ne_zero (hd _ hu).ne').continuousAt.continuousWithinAt)
    (fun _ hu=>hd _ (interior_subset hu)) ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
theorem Window.separate (h:Window Y q s t R) (ht:s<t):StrictMonoOn (gapH Y q s t) (Icc 0 R):=by
  have hd (x:ℝ) (hx:x∈Icc 0 R):HasDerivAt (gapH Y q s t)
      (x*(rail Y (tilt q t,x)-rail Y (tilt q s,x))) x:=by
    rw [mul_sub]
    exact (raise_deriv (h _ ⟨ht.le,le_rfl⟩ _ hx).2.2).sub (raise_deriv (h _ ⟨le_rfl,ht.le⟩ _ hx).2.2)
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun _ hu=>(hd _ hu).continuousAt.continuousWithinAt)
  intro x hx
  have hh:=interior_subset hx
  rw [interior_Icc] at hx
  rw [(hd _ hh).deriv]
  exact mul_pos hx.1 (sub_pos.mpr (h.inc ht hh))
theorem Window.increase (h:Window Y q s t R) (ht:s<t) (hx:x∈Ioc 0 R):raise Y (tilt q s,x)<raise Y (tilt q t,x):=by
  have hh:=h.separate ht ⟨le_rfl,hx.1.le.trans hx.2⟩ (Ioc_subset_Icc_self hx) hx.1
  have he:gapH Y q s t 0=0:=by simp [gapH,raise]
  rw [he] at hh;exact sub_pos.mp hh

def PeakLevel (Y:Row→ℝ) (q:Key) (r R:ℝ):=
  r∈Ioc 0 R∧0<rail Y (q,r)∧0<raise Y (q,r)∧∀x∈Ioc 0 R,raise Y (q,x)=raise Y (q,r)→x=r
theorem sides (h:PeakLevel Y q r R) (hd:∀x∈Icc 0 R,DifferentiableAt ℝ Y (q,x)):
    (∀x∈Ioo 0 r,raise Y (q,x)<raise Y (q,r)) ∧
      ∀x∈Ioc r R,raise Y (q,r)<raise Y (q,x):=by
  let g:=fun x=>raise Y (q,x)
  have hc:ContinuousOn g (Icc 0 R):=fun _ hx=>(raise_deriv (hd _ hx)).continuousAt.continuousWithinAt
  have h₀:g 0=0:=by simp [g,raise]
  constructor
  · intro x hx
    by_contra! hn
    obtain ⟨y,hy,he⟩:=intermediate_value_Icc hx.1.le (hc.mono (Icc_subset_Icc_right (hx.2.le.trans h.1.2)))
      ⟨(h₀.trans_lt h.2.2.1).le,hn⟩
    have hh:0<y:=hy.1.lt_of_ne (fun e=>by rw [←e,h₀] at he;exact h.2.2.1.ne he)
    exact (hy.2.trans_lt hx.2).ne (h.2.2.2 _ ⟨hh,hy.2.trans (hx.2.le.trans h.1.2)⟩ he)
  intro x hx
  by_contra! hn
  have hD:0<deriv (fun x=>g x-g r) r:=
    ((raise_deriv (hd _ (Ioc_subset_Icc_self h.1))).sub_const _).deriv.trans_gt (mul_pos h.1.1 h.2.1)
  have hT:=eventually_nhdsWithin_sign_eq_of_deriv_pos hD (sub_self _)
  obtain ⟨y,hy,he⟩:=((show ∀ᶠu in 𝓝[>] r,u∈Ioo r x from Ioo_mem_nhdsGT hx.1).and
    (hT.filter_mono nhdsWithin_le_nhds)).exists
  have hh:g r<g y:=sub_pos.mp (sign_eq_one_iff.mp (he.trans (sign_pos (sub_pos.mpr hy.1))))
  obtain ⟨z,hz,he⟩:=intermediate_value_Icc' hy.2.le
    (hc.mono (Icc_subset_Icc (h.1.1.trans hy.1).le hx.2)) ⟨hn,hh.le⟩
  exact (hy.1.trans_le hz.1).ne' (h.2.2.2 _ ⟨(h.1.1.trans hy.1).trans_le hz.1,hz.2.trans hx.2⟩ he)
theorem Window.holds (h:Window Y q s t R) (ht:s<t) (hh:PeakLevel Y (tilt q s) r R):
    PeakLevel Y (tilt q t) r R:=by
  obtain ⟨hl,hu⟩:=sides hh (fun x hx=>(h _ ⟨le_rfl,ht.le⟩ _ hx).2.2)
  have hr:=Ioc_subset_Icc_self hh.1
  refine ⟨hh.1,hh.2.1.trans (h.inc ht hr),hh.2.2.1.trans (h.increase ht hh.1),fun x hx he=>?_⟩
  rcases lt_trichotomy x r with hm|hm|hm
  · have hj:=h.separate ht (Ioc_subset_Icc_self hx) hr hm
    unfold gapH at hj;linarith only [hj,he,hl x ⟨hx.1,hm⟩]
  · exact hm
  have hj:=h.separate ht hr (Ioc_subset_Icc_self hx) hm
  unfold gapH at hj;linarith only [hj,he,hu x ⟨hm,hx.2⟩]
end Knit
end Arch

end Chambers.Ascend.Dune
