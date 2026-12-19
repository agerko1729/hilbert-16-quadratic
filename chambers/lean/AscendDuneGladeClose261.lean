import AscendDuneGladeScale261
import AscendDuneGladeNorth261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Stream.Rill (total)
variable {i:Angle} {w:Plane} {M:ℝ}

def Height (f:Coeff):=∃p,Summit p∧bud f p 0
def Slip (f:Coeff) (b M:ℝ) (i:Angle):=Focused.strength (axis i)<5∧
  ∀t> i.2,∃z∈Ioo i.2 t,Found f b M (i.1,z)

theorem retain {v:ℕ→Params} (h:Sun p) (hv:Converges v p) (h₀:∀n,Sun (v n))
    (hB:∀n,Free b (v n)) (hM:∀n,Gap (v n)<M):Guard b p ∧Gap p≤M:=by
  have hs:Sun (param (codeP p)):=by simpa
  have hg:Tendsto (fun n=>Gap (v n)) atTop (𝓝 (Gap p)):=by
    simpa only [Function.comp_def,Shelf.recover] using (gap_cont hs).tendsto.comp hv
  refine ⟨fun y hy=>?_,le_of_tendsto hg (Eventually.of_forall fun n=>(hM n).le)⟩
  have hn:Tendsto (fun n=>bank (v n) b y) atTop (𝓝 (bank p b y)):=by
    have hl:Tendsto (fun n=>((b,codeP (v n)),y)) atTop (𝓝 ((b,codeP p),y)):=
      (tendsto_const_nhds.prodMk_nhds hv).prodMk_nhds tendsto_const_nhds
    simpa only [Function.comp_def,Shelf.recover] using (bank_reg hs b y).tendsto.comp hl
  have hk:0≤bank p b y:=by
    apply ge_of_tendsto hn
    apply Eventually.of_forall
    intro n
    rw [bank_val (h₀ n) hy.2.ne]
    exact mul_nonneg (sub_nonneg.mpr (hB n _ hy).le) (sq_nonneg _)
  rw [bank_val h hy.2.ne] at hk
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hk (sq_pos_of_neg hy.2))

theorem endgame (h:Sun (axis i)) (ht:(axis i).θ<0) (hb:b∈Ioo 0 1) (hM:highGap (axis i)<M)
    (hh:∃ᶠu in 𝓝 i,Found f b M u):Height f∨Found f b M i∨Slip f b M i:=by
  obtain ⟨u,hu,h₀⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr hh)
  choose p m x hP he hB hN using hu
  let v:=fun n=>width (p n)
  have hK:IsCompact (area M):=isCompact_Icc.prod isCompact_Icc
  obtain ⟨w,hw,φ,hφ,hw'⟩:=hK.tendsto_subseq (x:=v) (fun n=>frame_in (hP n) (hN n))
  let c:=frame i w
  have hv:Converges (p ∘ φ) c:=by
    have he' n:frame (u n) (v n)=p n:=by rw [←he n];exact frame_of (hP n)
    have hj:=(framed h ht hw.1.1).tendsto.comp ((h₀.comp hφ.tendsto_atTop).prodMk_nhds hw')
    simpa only [Converges,Function.comp_def,he'] using hj
  have ha:Fixed (axis i) c:=fixed_frame i w
  have hk:=ha.sun h
  have hT:=ha.theta.symm.trans_lt ht
  obtain ⟨hG,hH⟩:=retain hk hv (fun n=>(hP (φ n)).toSun) (fun n=>hB (φ n)) (fun n=>hN (φ n))
  have hd:∃ᶠu in 𝓝 (codeP c),∃m x,Edge (param u) m x∧pt (param u) x∈land f:=by
    apply Tendsto.frequently hv
    apply Filter.Eventually.frequently
    apply Eventually.of_forall
    intro n
    rw [Shelf.recover]
    exact ⟨_,_,(hP (φ n)).toEdge,grow (hP (φ n))⟩
  obtain ⟨z,y,hz,hy,hf⟩:=tight hk hT hd
  have hf:bud f c y:=hf
  have hL:=hG.below hb.1 hk hT
  rcases hy with ⟨rfl,hv⟩|hy
  · exact .inl ⟨c,hf.summit hz hv hL,hf⟩
  have he:Facet c z y:=(hz.facet hL hy (hf.flat hz hy)).1
  rcases hz.box.1.eq_or_lt with ht|ht
  · right;right
    exact ⟨(hz.short ht.symm hy he.flat.ge).2.1,fun _ hr=>forward hz he ht.symm hb.2 hf hH hr⟩
  exact .inr (.inl (opened hz he ht hG hb.2 hf hH (ha.high.symm.trans_lt hM)))

end Glade

end Chambers.Ascend.Dune
