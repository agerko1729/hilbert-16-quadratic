import CrestMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}
open Ascend (Base vertex)
open Ascend.Basin (Mark)
open Ascend.Basin.Vale (Pin wind straight steering)
variable {d:Base} {a:Patch→Plane} {i:ℝ}
open Ascend.Basin.Vale (Core Above Outer)
variable {c:ℝ}

variable {D:Patch×ℝ→Base} {F:Patch×ℝ→Patch}
theorem bent (h:∀ᶠ v in 𝓝 (first p d),advance a J v)
    (hd:ContinuousAt D (code p,0)) (he:D (code p,0)=d)
    (hu:∀ v, F v=step ((v.1,D v),v.2)):Outer p a F c J:=by
  let Z:=(ℝ×Patch)×ℝ
  let X:Z:=((c,code p),0)
  let E:=fun w:Z=>((w.1.2,D (w.1.2,w.2)),w.2)
  have hc:ContinuousAt E X:=
    (continuousAt_fst.snd.prodMk (hd.comp_of_eq (continuousAt_fst.snd.prodMk continuousAt_snd) rfl)).prodMk continuousAt_snd
  have hh:E X=first p d:=by simp [E,X,first,he]
  rw [←hh] at h
  filter_upwards [hc.eventually h] with w hw u _ _ hr _ _ ht _ hs hj
  rw [hu] at hs hj ⊢
  exact hw u.r hr.le u.high ht hs hj

theorem direct {c:ℝ} (h:∀ᶠ v in 𝓝 (first p d),advance a J v):∀ᶠ b in 𝓝 d,Outer p a (straight b) c J:=by
  let X:=((code p,0):Patch×ℝ)
  have hh:∀ᶠ z:Base×(Patch×ℝ) in 𝓝 (d,X),advance a J ((z.2.1,z.1),z.2.2):=
    ((continuousAt_snd.fst.prodMk continuousAt_fst).prodMk continuousAt_snd.snd).eventually h
  obtain ⟨T,hT,S,hS,he⟩:=mem_nhds_prod_iff.mp hh
  filter_upwards [hT] with b hb
  have hu:∀ᶠ w:(ℝ×Patch)×ℝ in 𝓝 ((c,code p),0),(w.1.2,w.2)∈S:=
    (continuousAt_fst.snd.prodMk continuousAt_snd).eventually hS
  filter_upwards [hu] with w hw u _ _ hr _ _ ht _ hs hj
  have hv:=he (show (b,(w.1.2,w.2))∈T×ˢS from ⟨hb,hw⟩)
  have hf:straight b (w.1.2,w.2)=step ((w.1.2,b),w.2):=by
    simp [straight,step,Prod.ext_iff]
  rw [hf] at hs hj ⊢
  exact hv u.r hr.le u.high ht hs hj
def rod (d:Base) (z:Patch×ℝ):Base:=
  let p:=form z.1
  (d.1,d.2.1,-((2*p.C*p.A+p.e)*d.1+p.A*d.2.1+z.2*d.1*(p.C*d.1+d.2.1)))
theorem guided (h:∀ᶠ v in 𝓝 (first p d),advance a J v) (ht:Ascend.Basin.Vale.Tangent p d):
    Outer p a (steering d) c J:=by
  have hg:ContinuousAt (rod d) (code p,0):=by unfold rod form;dsimp only;fun_prop
  have he:rod d (code p,0)=d:=by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    simp only [rod,form,code,Ascend.base,zero_mul,add_zero]
    unfold Ascend.Basin.Vale.Tangent at ht
    linarith only [ht]
  refine bent h hg he ?_
  intro w
  ext <;>simp [step,rod,steering,Ascend.Basin.Vale.forward,form] <;>ring
end Transfer
end Chambers.Crest