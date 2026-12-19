import SkiesCypressMargin261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

variable {z:Signal} {a b L H:ℝ}

open Dune.Course (Lift)
def pushes (p:Params) (k:Base) (s:ℝ):=∀v:Flight p,∃l:Lift v,∃a>0,∀y,0<y→a*(1+y)≤(-s)*l.act k y
theorem robust (h:Critical m p D z):
    ∀ᶠw in 𝓝 z,Area (par p w)→D w.1=0→0<w.2.1→0<w.2.2→
      ∀s r:ℝ,0<s*r→pushes (par p w) (r • (vector p w).2) s:=by
  filter_upwards [h.free,h.κ_ct.eventually_const_lt h.active,continuousAt_fst.eventually h.reg.eventually]
    with w hw hk hu hp hz hd he s r hs v
  have hu:Regular m (par p w) D w.1:=regular_fit hu
  obtain ⟨b⟩:=space_or v hu hp hd he (fun hn=>hw (failure v hu hp hk rfl hz hn))
  obtain ⟨k⟩:=b.paste
  refine ⟨k.tie hp r,s*r*κ (par p w)*k.r,mul_pos (mul_pos hs hk) k.pos,fun y hy=>?_⟩
  rw [vector,k.balance hp hy r]
  linarith only [mul_le_mul_of_nonneg_left (k.loss y hy) (mul_pos hs hk).le]
def fraction (p:Params) (k:Base):=k.1/(V p).1
def debt (p:Params) (k:Base):=((V p).2.2-k.2.2/fraction p k)/κ p
def fee (p:Params) (k:Base):=((V p).2.1-k.2.1/fraction p k)/κ p
def bundle (p:Params) (z:Point×Base):Signal:=(z.1,debt (fit p z.1.2) z.2,fee (fit p z.1.2) z.2)
theorem unroll (h:Area p) (he:0<κ p) (k:Base) (ht:k.1≠0):
    fraction p k • (pull p (debt p k) (fee p k)).2=k:=by
  have hs: (V p).1≠0:=(Bautin.Sky.Press.stem h).ne
  have hu:fraction p k≠0:=div_ne_zero ht hs
  rw [Yew.pull_eq]
  refine Prod.ext (div_mul_cancel₀ k.1 hs) (Prod.ext ?_ ?_)
  · change fraction p k*((V p).2.1-κ p*fee p k)=k.2.1
    unfold fee;field_simp;ring
  change fraction p k*((V p).2.2-κ p*debt p k)=k.2.2
  unfold debt;field_simp;ring
theorem fraction_eq (h:Area p) (r d e:ℝ):fraction p (r • (pull p d e).2)=r:=by
  rw [fraction,Yew.pull_eq];exact mul_div_cancel_right₀ _ (Bautin.Sky.Press.stem h).ne
theorem bundle_eq (h:Critical m p D z) {r:ℝ} (hr:r≠0):bundle p (z.1,r • (vector p z).2)=z:=by
  let k:=par p z
  have he:=fraction_eq h.area r z.2.1 z.2.2
  have hk:κ k≠0:=h.active.ne'
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change debt k (r • (pull k z.2.1 z.2.2).2)=z.2.1
    rw [debt,he,Yew.pull_eq]
    change ((V k).2.2-r*((V k).2.2-κ k*z.2.1)/r)/κ k=z.2.1
    field_simp;ring
  change fee k (r • (pull k z.2.1 z.2.2).2)=z.2.2
  rw [fee,he,Yew.pull_eq]
  change ((V k).2.1-r*((V k).2.1-κ k*z.2.2)/r)/κ k=z.2.2
  field_simp;ring
end Chambers.Skies.Median.Haven.Cypress