import AscendDuneSillCue261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

def slopeA (p:Params) (u:Base):=2/(1+u.1)-p.k
def thread (p:Params) (z:Base×Base):=z.2.1/slopeA p z.1
def broad (p:Params) (z:Base×Base):=z.2.2.1/thread p z-(-p.k*p.θ-z.1.2.1/(1+z.1.1))
def depth (p:Params) (z:Base×Base):=((p.q*z.1.1-p.k)*z.1.2.1+p.k*(1+z.1.1)^2*p.θ)/(1+z.1.1)+
    2*(p.q-p.k*z.1.1)/(z.1.1*(1+z.1.1))*z.1.2.2-z.1.1*broad p z-z.2.2.2/thread p z
def Fits (p:Params) (v:Base):=∃b s t:ℝ,0<b∧0<s∧0<t∧v=b • wind p s (-t)
theorem fits (hp:swing p≠0) (hv:0<thread p (read p,d)) (hs:0<broad p (read p,d)) (ht:0<depth p (read p,d)):Fits p d:=by
  let j:Base×Base:=(read p,d)
  refine ⟨thread p j,broad p j,depth p j,hv,hs,ht,?_⟩
  have hb:thread p j≠0:=hv.ne'
  apply Prod.ext
  · exact (div_mul_cancel₀ _ hp).symm
  apply Prod.ext
  · change d.2.1=thread p j*(drift p (total p)+(d.2.1/thread p j-drift p (total p)))
    field_simp;ring
  change d.2.2=thread p j*(climb p-p.A*broad p j+ -(climb p-p.A*broad p j-d.2.2/thread p j))
  field_simp;ring
theorem Cue.around (h:Cue p i B d) (hp:Sun p):∀ᶠv:Base×Base in 𝓝 (read p,d),Fits (body p v.1) v.2:=by
  obtain ⟨s,t,hs,ht,he⟩:=h.lift
  let j:Base×Base:=(read p,d)
  have hh:slopeA p j.1<0:=by rw [he] at h;exact h.fast
  have h₁:thread p j=1:=by unfold thread;change d.1/slopeA p j.1=1;rw [he];exact div_self hh.ne
  have h₂:broad p j=s:=by
    change d.2.1/thread p j-drift p (total p)=s
    rw [h₁,div_one,he];simp [wind]
  have h₃:depth p j=t:=by
    change climb p-p.A*broad p j-d.2.2/thread p j=t
    rw [h₁,div_one,h₂,he];dsimp [wind];ring
  have hA:0<j.1.1:=hp.pos
  have hM:0<thread p j:=h₁.trans_gt zero_lt_one
  have hE':ContinuousAt (fun v:Base×Base=>slopeA p v.1) j:=by unfold slopeA;fun_prop (disch:=positivity)
  have hm:=hh.ne
  have hM':ContinuousAt (thread p) j:=by unfold thread;fun_prop (disch:=positivity)
  have hS':ContinuousAt (broad p) j:=by unfold broad;fun_prop (disch:=positivity)
  have hT':ContinuousAt (depth p) j:=by unfold depth;fun_prop (disch:=positivity)
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioi_mem_nhds hA),hE'.eventually_ne hm,
    hM'.eventually_mem (Ioi_mem_nhds hM),hS'.eventually_mem (Ioi_mem_nhds (h₂.trans_gt hs)),
    hT'.eventually_mem (Ioi_mem_nhds (h₃.trans_gt ht))] with v ha he hm hs ht
  have hw:=sun (u:=v.1) hp ha
  refine fits he ?_ ?_ ?_ <;>rw [read_body hw]
  ·exact hm
  ·exact hs
  exact ht

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
