import AscendDuneWoolLace261
import AscendDuneWoolLoft261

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

def Field (p:Params) (z:Plane):=point p z.1 z.2
def meadow (f:Coeff) (p:Params):Set Plane:={z|z.1≤p.A∧Bud f (Field p z)}
def mound (f:Coeff) (p:Params):Set Plane:=closure (meadow f p) ∩ {z|∃x,Hook f (Field p z) x}
theorem start (h:Bud f p):(p.A,p.β)∈meadow f p:=⟨le_rfl,by simpa [Field,self h.1.1.toWeak.rest]⟩
theorem field_reg (p:Params):Continuous (fun z:Plane=>codeP (Field p z)):=by
  simp only [Field,recorded,chart];fun_prop
theorem raises (h:Sun p) (hs:Side p) (hz:z∈meadow f p)
    (hB:∀v∈meadow f p,v.2<t):∃w∈mound f p,z.2≤w.2:=by
  have ha:0<z.1:=hz.2.1.1.pos
  have hu:Side (Field p z):=⟨hs.1,hz.1.trans_lt hs.2⟩
  have hv:(Field p z).β=z.2:=(zeros h ha).2
  have hy:=hz.2.rise hu (hv.trans_le (hB _ hz).le)
  rw [hv] at hy
  rcases hy with hy|⟨x,hx,hw,hr⟩
  · exact (lt_irrefl _ (hB (z.1,t) ⟨hz.1,hy⟩)).elim
  refine ⟨(z.1,x),⟨?_,hr⟩,hx.1.le⟩
  have he:Continuous (fun y:ℝ=>(z.1,y)):=by fun_prop
  apply mem_closure_of_tendsto ((he.tendsto x).mono_left (nhdsWithin_le_nhds (s:=Iio x)))
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact ⟨hz.1,hw _ (Ioo_subset_Ico_self hy)⟩
theorem shape_support (h:Sun p) (hB:∀v∈meadow f p,v.2<t):closure (meadow f p)⊆Icc (0,0) (p.A,t):=by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  have he:0<z.1:=hz.2.1.1.pos
  have hv:0<z.2:=((zeros h he).2).symm.trans_gt hz.2.1.1.away
  exact ⟨⟨he.le,hv.le⟩,hz.1,(hB _ hz).le⟩
theorem closed_mound {z:Plane} (h:Sun p) (hθ:p.θ<0) (hs:Side p) (hB:∀v∈meadow f p,v.2<t)
    (hz:z∈closure (mound f p)):z∈closure (meadow f p) ∧ Good (Field p z):=by
  have hu:=shape_support h hB
  have hm:=closure_minimal (inter_subset_left:mound f p⊆closure (meadow f p)) isClosed_closure hz
  have hk:codeP (Field p z)∈closure (Fringe f):=by
    apply closure_minimal (s:=mound f p) _ (isClosed_closure.preimage (field_reg p)) hz
    intro v hv
    apply subset_closure
    obtain ⟨x,hx⟩:=hv.2
    change 1/3<(param (codeP (Field p v))).q ∧ _
    simp only [Shelf.recover]
    exact ⟨hs.1,((hu hv.1).2.1.trans_lt hs.2),x,hx⟩
  have ha:0<z.1:=held hk h.left
  have hw:Sun (Field p z):=sun h ha
  have he:(Field p z).A≤port (Field p z):=(((hu hm).2.1.trans_lt hs.2).trans (hierarchy h hs.1).2).le
  have hv:(Field p z).θ<0:=hθ
  exact ⟨hm,by simpa using fringe_good hk (by simpa) (by simpa) (by simpa)⟩
end Wool
end Arch

end Chambers.Ascend.Dune
