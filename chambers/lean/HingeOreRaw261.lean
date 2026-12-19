import HingeOreSpark261
import ReefRecruit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)

open Rock.Reef (Kind)
open Rock.Reef.Zoom (Fit)
open Rock.Marina (Sharp)
def Price (p:Raw) (m:Plane):Prop:=Fit p m ∧ Sharp p.q p.B p.C
theorem recruit (hm:0<determinant M) (hp:Price p m) (hd:0<det p.make m)
    (ht:tr p.make m=0) (h₁:Hopf.first p.make m=0) (h₂:0<Hopf.second p.make m):
    ∃ε>0,∀ᶠz in 𝓝 (p.make,m),∀g (q:Raw),q.make=z.1→Price q z.2→Pushes M z.2 g q.make→Right g ε:=by
  obtain ⟨i,hi,ε,he,hl⟩:=hp.1.meets hp.2.1 hp.2.2.1 hp.2.2.2.1 hd ht h₁ (fun _=>h₂)
  have hk:0 < i.s:=pos_of_mul_pos_right hi h₂.le
  let K (z:Coeff×Plane) (v:Plane):=act M v+z.2
  have hc:ContinuousAt (fun z:(Coeff×Plane)×Plane=>K z.1 z.2) ((p.make,m),0):=by unfold K act;fun_prop
  obtain ⟨δ,hδ,hh⟩:=Rock.Reef.Tie.radius hc (show K (p.make,m) 0=m by simp [K,act_zero]) he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hl,hh] with z hl hh g q he hp hh' h hs ht hsmall
  have hu:Patch q.make:=(hs.patch (h.guide ht)).push hh' hm
  have hf:=hu.sharp hp.2
  have hg:=hh'.regular.mp hf
  have hr:=hh'.joined hm hg
  have hx:tr q.make z.2=tr g 0:=by simpa only [act_zero,zero_add] using (hh'.eigenvalues 0).1
  have ht':0<tr q.make z.2:=hx.symm ▸ ht
  have he':Pushes M z.2 ((1:ℝ) • g) q.make:=by rw [one_smul];exact hh'
  have ha:=Rock.Reef.Tie.little he' one_ne_zero hh hsmall
  rw [←he] at hl
  have hw:=hl _ rfl hp.1 (mul_pos ht' hk) hf ha
  have hs:=Rock.Reef.Zoom.reaches hw (mul_pos ht' hk)
  rw [Corners.clockwise,if_pos ht'] at hs
  exact ⟨hg,(show Rock.Spring.Access q.make from hs).prepend hr⟩
theorem price (hp:Price p m):
    ∀ᶠz in 𝓝 (p.make,m),∀q:Raw,q.make=z.1→vel q.make z.2=0→Price q z.2:=by
  let P (z:Coeff×Plane):= (1-z.1 3)*(1+2*z.1 3)^2*z.1 5+z.1 3*(1+z.1 3)*(z.1 4)^2
  have hc:Continuous P:=by unfold P;fun_prop
  have h (i:Fin 12):ContinuousAt (fun z:Coeff×Plane=>z.1 i) (p.make,m):=by fun_prop
  obtain ⟨⟨hg,hy,_⟩,hq,hr,hs,hb⟩:=hp
  filter_upwards [(h 6).eventually_const_lt hg,(continuous_snd.snd.continuousAt (x:=(p.make,m))).eventually_const_lt hy,
    (h 3).eventually_const_lt hq,(h 3).eventually_lt_const hr,
    (hc.continuousAt (x:=(p.make,m))).eventually_const_lt hs,(h 4).eventually_ne hb] with z hg hy hq hr hs hb q he hz
  unfold P at hs
  rw [←he] at hg hq hr hs hb
  exact ⟨⟨hg,hy,hz⟩,hq,hr,hs,hb⟩

end Ore

end Chambers.Hinge
