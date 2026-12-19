import AscendDuneLinenDown261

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

namespace Linen
open FourCycles Confinement Restoration One.Stable
open Joint
open Motion (col)
open Load (Thread)
variable {L R : ℝ}

theorem drips (h:Stays 1 false f (param v)) (hs:∀x∈Icc 0 v.2.2.2,Sheet (param (down v x))):
    Balance.Home false f:=by
  let t:=v.2.2.2
  have ht:0<t:=h.1.height
  have h₀:Stays 1 false f (param (down v 0)):=by simpa
  have hr:Prior f v t:=by
    intro x hx
    apply Duets.forever (Q:=fun y=>Stays 1 false f (param (down v y))) h₀ _ _ x ⟨hx.1,le_rfl⟩
    · exact fun y _ hh=>((steady v).continuousAt.eventually hh.near).mono fun _ hk _=>hk
    intro y hy hh
    have he:y∈Ioo 0 t:=⟨hy.1,hy.2.trans_lt hx.2⟩
    exact Prior.next hh he (hs _ (Ioo_subset_Icc_self he))
  let c:=param (down v t)
  obtain ⟨ha,hb,m,R,hw,_⟩:=hs t ⟨ht.le,le_rfl⟩
  have hE:=hw.toGood.sheet (show (down v t).2.2.2=0 by simp [down,t])
  have hn:Near f c:=⟨⟨hw.toGood,ha,hE.pole,hw.safe⟩,hr.touch ht⟩
  apply empty_home hn
  refine ⟨hb,fun x hx=>?_⟩
  have hh:Hook f c x:=⟨hn,hb,hx⟩
  obtain ⟨r,hR,_,hS⟩:=inner_dip hE hb hx.ray.pos
  exact hr.blocks ht hw.toGood hx hh.flat hR hS
end Linen
theorem weak_neg (h:Near f p) (hs:Ascend.score p<0):Balance.Home false f:=by
  obtain ⟨v,hv,hE⟩:=(h.touch.and_eventually (Linen.segment_near h.toWeak.rest.level (Linen.together h hs))).exists
  exact Linen.drips hv hE
theorem regular_weak (h:Near f p) (hs:Ascend.score p≠0):Balance.Home false f:=
  hs.lt_or_gt.elim (weak_neg h) (positive h)
end Arch

end Chambers.Ascend.Dune
