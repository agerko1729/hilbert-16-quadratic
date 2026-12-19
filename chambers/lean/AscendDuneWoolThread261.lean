import AscendDuneWoolHem261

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

namespace Wool

def link (p:Params) (k:ℝ):=thread p (weight p k)
theorem grows_open (h:Sun p) (hθ:p.θ<0) (hq:1/3<p.q) (hA:0<s) (hst:s<t) (hT:t≤1/2)
    (hw:0<weight p k t) (hu:Grows f (link p k) s t):Good (link p k t):=by
  let g:=link p k
  have h₀:=hA.trans hst
  have hl:Channel.Lane (g t):=lane h h₀ hw hθ
  have hI x (hx:x∈Icc s t):x∈Ioo 0 (port p):=⟨hA.trans_le hx.1,(hx.2.trans hT).trans_lt (half_ok h hq.le).2⟩
  have hD x (hx:x∈Icc s t):=move h (hI _ hx) (weightD (k:=k) h hθ (hI _ hx))
  have he:0≤hi (g t):=(room_id h t).trans_ge (mul_nonneg h.k_pos.le (sub_nonneg.mpr (hI _ ⟨hst.le,le_rfl⟩).2.le))
  apply hl.bay _ (hl.rear he)
  rcases le_total 0 (lo (g t)) with hL|hL
  · exact hl.front hL
  have hf:∀y∈Ioo 0 t,0<(g t).R y:=by
    intro y hy
    apply (hD _ ⟨hst.le,le_rfl⟩).hold hy.1.ne' hy.2
    have hΔ:∀ᶠz:Plane in 𝓝 (t,y),z.2<z.1:=continuousAt_snd.eventually_lt continuousAt_fst hy.2
    filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hst),
      continuousAt_snd.eventually_mem (Ioi_mem_nhds hy.1),hΔ] with z hz hY hA he
    have hB:=hu _ ⟨hz.le,he⟩
    let p':=g z.1
    have hk:=hB.1.1.toWeak.rest
    have hs:squeeze p'<0:=div_neg_of_neg_of_pos hB.1.2 (mul_pos hk.pos (add_pos zero_lt_one hk.pos))
    refine ⟨?_,?_,hD _ ⟨hz.le,he.le⟩⟩
    · exact lt_of_not_ge fun hm=>(Dune.fall hB.1.1.pure hY hA hm).ne hk.flat
    change 0≤power p' (boost p' (-squeeze p')) z.2
    rw [boost_force]
    have ha:0<p'.A:=hk.pos
    linarith only [mul_neg_of_neg_of_pos hs ha]
  exact ⟨fun y hy hu=>hf y ⟨hy,hu⟩,fun e=>Course.slope_neg hl hL e (fun y hy=>(hf y hy).le)⟩

theorem forward (h:Sun p) (ht:p.θ<0) (hq:1/3<p.q) (hs:0<s) (hu:s≤1/2)
    (hk:∀x∈Icc s (1/2:ℝ),3*(-p.θ)≤weight p k x) (hb:Bud f (link p k s)):
    Bud f (link p k (1/2)) ∨ ∃x∈Ioc s (1/2:ℝ),Grows f (link p k) s x ∧ ∃r,Hook f (link p k x) r:=by
  let g:=link p k
  have hT:=half_ok h hq.le
  apply hb.or_hook hu
  · intro x hx
    exact moving h (hs.trans_le hx.1) (weightD h ht ⟨hs.trans_le hx.1,hx.2.trans_lt hT.2⟩).continuousAt
  intro x hx hg
  have hv:=hk _ (Ioc_subset_Icc_self hx)
  have he:=grows_open h ht hq hs hx.1 hx.2 ((mul_pos (by norm_num) (neg_pos.mpr ht)).trans_le hv) hg
  have h₀:(g x).α=0:=(zeros h (hs.trans hx.1)).1
  have h₁:(g x).β=weight p k x:=(zeros h (hs.trans hx.1)).2
  exact ⟨⟨he,ht,h₀,hq,hx.2.trans_lt hT.1⟩,rear (he.rest h₀) ht (show Quiet (g x) by rw [Quiet,h₁];exact hv)⟩
end Wool
end Arch

end Chambers.Ascend.Dune
