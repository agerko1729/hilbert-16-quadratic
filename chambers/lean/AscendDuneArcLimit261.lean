import AscendDuneArcTip261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}
open ChamberFlightGap (Clear)
open ChamberFlightConvergence (Returns)
variable {r:ℕ→ℝ}
theorem projection (h : FullBox p b) (w : LargerSide p)
    {v : ℕ → Base} {m' : ℕ → Plane} (hv : Tendsto v atTop (𝓝 (base p)))
    (hm : Tendsto m' atTop (𝓝 m))
    (he : ∀ n, LargerSide (fit p (v n))) (hb : ∀ n, 0≤(fit p (v n)).β) (u : ∀ n, Red (fit p (v n)) (m' n) (r n)) :
    Short p ∧ p.field.eval m=0 ∧ p.A≤m.2 ∧
      ((p.field.trace m=0 ∧ idx p≤p.A) ∨ ∃ G P y, G⊆upperHalfPlane ∧ ReturnAt p.field G P y ∧ 1≤deriv P y ∧ Surrounds G m) := by
  let q (n : ℕ) := fit p (v n)
  choose B hB using fun n => (u n).box (he n) (hb n)
  have hc : ChamberPeriodicLimit.converges (fun n => (q n).field) p.field := by
    simpa only [ChamberPeriodicLimit.converges,Function.comp_def,original,q] using
      (fit_reg p).continuous.continuousAt.tendsto.comp hv
  have ev : Continuous (fun z : Base × Plane => (fit p z.1).field.eval z.2) := by
    simp only [fit,Params.field,Field.eval,Poly.eval];fun_prop
  have hzero : p.field.eval m=0 := by
    apply tendsto_nhds_unique (ev.continuousAt.tendsto.comp (hv.prodMk_nhds hm))
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (u n).edge.zero.symm))
  have ha : p.A≤m.2 := le_of_tendsto_of_tendsto hv.fst_nhds hm.snd_nhds
    (Eventually.of_forall (fun n => ((u n).above (he n).hp).le))
  have soft : Soft p := by
    intro y hy
    have hc : Continuous (fun t : Base => (fit p t).R y) := by
      simp only [Params.R,Params.xNull,fit];fun_prop
    apply ge_of_tendsto (hc.continuousAt.tendsto.comp hv)
    filter_upwards [hv.fst_nhds.eventually (Ioi_mem_nhds hy.2)] with n hn
    exact ((u n).short (hB n) y ⟨hy.1,hn⟩).le
  have hd := (h.cap_zero w soft hzero ha).2
  have hz : Clear true p m := fun _ _ hx ht => h.unique_zero w soft hzero ha ht hx
  choose G P r hG hs hr ht using fun n => middle (u n).edge (u n).kink
  have H : Returns q m' G true P r :=
    ⟨fun n => (u n).edge.zero,hs,hG,hr,Eventually.of_forall ht⟩
  rcases ChamberFlightConvergence.sequence H hc hm ⟨w.pos,w.left,w.right⟩ hd (gap_larger w) hz with hf|hf
  swap
  · obtain ⟨_,_,_,_,L,_,J,_⟩ := hf
    obtain ⟨Q,x,hQ⟩ := J.returns
    refine ⟨?_,hzero,ha,.inr ⟨_,Q,x,J.upper,hQ,(J.physical hQ).2,J.enclosed⟩⟩
    exact fun _ hy => h.projection J.upper hQ (J.physical hQ).2 hzero ha J.enclosed hy
  have hidx:idx p≤p.A:=by
    by_contra! hb
    have hA:m.2=p.A:=congrArg Prod.snd (wide_vertex w hzero (w.pos.trans_le ha) hf.1).1
    have hP:0< idx p-m.2:=by linarith only [hb,hA]
    obtain ⟨n,hn,hE⟩:=((hv.fst_nhds.eventually (Iio_mem_nhds hb)).and (hf.2 _ hP)).exists
    obtain ⟨z,hz,hv⟩:=long (hB n) (hG n) (hr n) (ht n) hn.le
    change idx p<z.2 at hv
    have hlen:=hE z hz
    have hh:=ChamberFlightRadius.euclid_sq (z-m)
    simp only [Prod.snd_sub] at hh
    have hm:z.2-m.2≤ChamberFlightRadius.euclid (z-m):=by
      nlinarith only [hh,sq_nonneg (z-m).1,ChamberFlightRadius.euclid_nonneg (z-m)]
    linarith only [hv,hm,hlen]
  refine ⟨?_,hzero,ha,.inl ⟨hf.1,hidx⟩⟩
  intro y hy
  rcases lt_or_ge (N p y) 0 with hl|hl
  swap
  · exact h.short (by linarith [hy.1]) hy.2 hy.1.ne' hl
  have hg : Continuous (fun t : Base => N (fit p t) y) := by simp only [N,fit];fun_prop
  have hneg : ∀ᶠ n in atTop, N (q n) y<0 :=
    (hg.continuousAt.tendsto.comp hv).eventually (Iio_mem_nhds hl)
  have hp : 0<m.2-y := sub_pos.mpr (hy.2.trans_le ha)
  obtain ⟨n,hn,hyn,hh⟩ := (hneg.and ((hv.fst_nhds.eventually (Ioi_mem_nhds hy.2)).and
    (hf.2 (m.2-y) hp))).exists
  obtain ⟨z,hz,hzy⟩ := (hB n).reaches (hG n) (hr n) (ht n) ⟨hy.1,hyn⟩ hn
  have hdist := hh z hz
  have hsq := ChamberFlightRadius.euclid_sq (z-m)
  simp only [Prod.snd_sub] at hsq
  have lower : m.2-z.2 ≤ ChamberFlightRadius.euclid (z-m) := by
    nlinarith only [hsq,sq_nonneg (z-m).1,ChamberFlightRadius.euclid_nonneg (z-m)]
  linarith only [lower,hzy,hdist]
end Arc
end Arch

end Chambers.Ascend.Dune
