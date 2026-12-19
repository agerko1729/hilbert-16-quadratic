import SkiesYewTilt261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

open Dune.Course (Lift signal)
open Bautin.Sky.Press (V shape rock rim_bound rim_D stroke edit_rate stem levy)
variable {v:Flight p} {d e s:ℝ}
def addscaled (l k:Lift v) (a b:ℝ):Lift v where
  f y:=a*l.f y+b*k.f y
  g y:=a*l.g y+b*k.g y
  slope y hy:=by
    apply (((l.slope y hy).const_mul a).fun_add ((k.slope y hy).const_mul b)).congr_deriv
    ring
  bounded:=by
    obtain ⟨M,hM⟩:=l.bounded
    obtain ⟨N,hN⟩:=k.bounded
    have he(y f g:ℝ)(h:|(1+y)*f|≤M)(k:|(1+y)*g|≤N):|(1+y)*(a*f+b*g)|≤|a| *M+|b| *N:=by
      rw [mul_add,mul_left_comm (1+y) a,mul_left_comm (1+y) b]
      exact (abs_add_le ..).trans (by rw [abs_mul a,abs_mul b];gcongr)
    exact ⟨_,fun y hy=>⟨he y _ _ (hM y hy).1 (hN y hy).1,he y _ _ (hM y hy).2 (hN y hy).2⟩⟩
def rim (v:Flight p) (h:Area p):Lift v:=
  ⟨fun y=>shape p (v.tangent y) y,fun y=>rock p (v.tangent y) (v.ratioTerm y) y,fun _ hy=>rim_D v h.range hy,rim_bound v⟩
theorem pull_eq (p:Params) (d e:ℝ):(pull p d e).2=((V p).1,(V p).2.1-κ p*e,(V p).2.2-κ p*d):=by
  ext <;>simp [pull,Basin.compete,Joint.pure,bias,shear,V,Ascend.base];ring
def Slack.tie (h:Slack v d e) (hp:Area p) (s:ℝ):Lift v:=
  addscaled (rim v hp) h.addend s (s*κ p)
theorem Slack.balance (h:Slack v d e) (hp:Area p) (hy:0<y) (s:ℝ):
    (h.tie hp s).act (s • (pull p d e).2) y=s*κ p*(h.f y-factor v y*h.b y-debt v d e y):=by
  let k:=s • (pull p d e).2
  have hS:stroke p k=s:=by
    unfold stroke k;rw [pull_eq];exact mul_div_cancel_right₀ _ (stem hp).ne
  have he:=edit_rate v hp k hy
  dsimp only at he
  rw [hS] at he
  have hf:=h.bill hy
  change (h.tie hp s).act k y=_
  have hh:k.2.1=s*((V p).2.1-κ p*e)∧k.2.2=s*((V p).2.2-κ p*d):=by unfold k;rw [pull_eq];exact ⟨rfl,rfl⟩
  rw [hh.1,hh.2] at he
  simp only [Slack.tie,Lift.act,signal,addscaled,rim,Slack.addend,debt,speed,levy] at hf he ⊢
  linear_combination he+s*(κ p)*hf
theorem circuit_pressure (v:Flight p) (h:Regular m p D u) (hp:Area p) (hk:0<κ p)
    (hu:u.2=base p) (hz:D u=0) (hr:col D rad u=0)
    (hd:0<d) (he:0<e) (hc:col D (pull p d e) u≤0) (hs:s^2=1):
    ∃l:Lift v,∃a>0,∀y,0<y→a*(1+y)≤(-s)*l.act (s • (pull p d e).2) y:=by
  obtain ⟨r⟩:=space v h hp hk hu hz hr hd he hc
  obtain ⟨w⟩:=r.paste
  refine ⟨w.tie hp s,κ p*w.r,mul_pos hk w.pos,fun y hy=>?_⟩
  rw [w.balance hp hy s]
  have hu(x:ℝ): -s*(s*κ p*x)= -(κ p*x):=by linear_combination -(κ p*x)*hs
  rw [hu];linarith only [mul_le_mul_of_nonneg_left (w.loss y hy) hk.le]
end Chambers.Skies.Median.Haven.Yew