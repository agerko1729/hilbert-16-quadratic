import AscendDuneArchGuard261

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
theorem Weak.near (h:Weak (param v)):∀ᶠw in 𝓝 v,w.2.2.2=0 → Weak (param w):=by
  have hu:=Limit.simple_no_circuit (fun _ he=>(h.pure _ he).ne') h.toSun.infinity h.safe
  filter_upwards [h.toGood.near,(Shelf.works h.left).eventually hu,
    (steady h.toSun).1.eventually_mem (Iio_mem_nhds h.angle)] with w hw he ht hv
  exact ⟨hw,ht,(hw.sheet hv).pole,he⟩
theorem Near.stays (h:Near f c) (hz:Zone c):∀ᶠw in 𝓝 (codeP c),w.2.2.2=0→Near f (param w):=by
  have hh:Weak (param (codeP c)):=by simpa using h.toWeak
  filter_upwards [hh.near,h.touch.keep (h.nurture hz)] with w hw hv he
  exact ⟨hw he,by simpa only [Shelf.record] using hv he⟩
theorem Near.ride {S:Set ℝ} {g:ℝ→Params} (h:Near f (g s)) (ht:IsPreconnected S)
    (hs:s∈S) (hv:t∈S) (hr:ContinuousOn (fun x=>codeP (g x)) S)
    (hh:∀x∈S,Weak (g x) ∧ Zone (g x)):Near f (g t):=by
  let u:=fun x=>codeP (g x)
  have he:∀w∈u '' S,w.2.2.2=0 ∧ (Touch 1 false f w→Nurture 1 false w):=by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hw,hz⟩:=hh _ hx
    exact ⟨hw.rest.level,fun hv=>(show Near f (g x) from ⟨hw,hv⟩).nurture hz⟩
  exact ⟨(hh _ hv).1,h.touch.spread (ht.image u hr) (mem_image_of_mem _ hs) he _ (mem_image_of_mem _ hv)⟩
theorem rose (h:Rest c) (hb:c.β<b) (hx:x<c.A*(b-c.β)):
    Heat (cool c x).flipped (point c c.A b).flipped:=by
  refine ⟨rfl,rfl,?_⟩
  intro y hy
  have he:=c.interpolate_e h.toSun.pos h.bank.ne'
  rw [h.pole,sub_zero] at he
  have hj:=h.ceiling
  have hp:=h.toSun.pos
  have hv:=mul_pos (mul_pos hp (sub_pos.mpr hb)) hy
  simp only [cool,point,chart,Shelf.form,Params.flipped]
  rw [←hj,he]
  unfold Ascend.ceiling
  change c.C*y^2+ -((c.C+(1+c.q)*c.t^2)*(1-c.A)-c.β)/c.A*y+(_+x)/c.A^2< _
  unfold Params.t
  field_simp;linarith only [hx,hv]
theorem hotter (h:Near f c) (he:Zone c) (hb:c.β<b):¬Nonempty (Flight (point c c.A b).flipped):=by
  obtain ⟨x,hx,m,z,w⟩:=h.hot he (mul_pos h.pos (sub_pos.mpr hb))
  exact w.heat_back h.angle (rose h.toWeak.rest hb hx.2)
theorem Near.adjust (h:Near f c) (hz:Zone c) (he:Benign c) (hs:Ascend.score c≤0)
    (hb:c.β≤b) (ha:Ascend.score (point c c.A b)≤0) (hk:Zone (point c c.A b)):
    Near f (point c c.A b):=by
  let g:=point c c.A
  have hg:Near f (g c.β):=by simpa [g,self h.toWeak.rest]
  have hv:Continuous (fun x=>codeP (g x)):=by
    simp only [g,recorded];unfold chart;fun_prop
  apply hg.ride isPreconnected_Icc ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hv.continuousOn
  intro x hx
  rcases hx.1.eq_or_lt with rfl|hh
  · exact ⟨hg.toWeak,by simpa [g,self h.toWeak.rest]⟩
  have hu:=above h.toGood h.pole h.angle hh.le
  have hr:=hu.rest (zeros h.toSun h.pos).1
  have hy (x:ℝ):Ascend.score (g x)=(c.q*c.A-c.k)*x+c.k*(1+c.A)^2*c.θ:=by
    unfold Ascend.score g;rw [(zeros h.toSun h.pos).2];rfl
  have hw:Ascend.score (g x)≤0 ∧ Zone (g x):=by
    rcases lt_or_ge (c.q*c.A-c.k) 0 with hf|hf
    · have hg:Ascend.score (g x)<0:=by rw [hy];unfold Ascend.score at hs;linarith only [hs,mul_lt_mul_of_neg_left hh hf]
      exact ⟨hg.le,.inr ⟨he,hg⟩⟩
    have hv:Ascend.score (g x)≤Ascend.score (g b):=by rw [hy,hy];gcongr;exact hx.2
    exact ⟨hv.trans ha,hk.imp id (fun hh=>⟨he,hv.trans_lt hh.2⟩)⟩
  refine ⟨⟨hu,h.angle,hr.pole,fun hn=>?_⟩,hw.2⟩
  exact (hu.toSun.emits hu.pure hn).elim (soft hr h.angle he hw.1) (hotter h hz hh)
end Arch
end Chambers.Ascend.Dune
