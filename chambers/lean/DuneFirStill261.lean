import DuneFirTravel261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

open Bautin.Sky.Press (V)
open Bautin.Sky.Pull (recoil)
theorem High.static (h:High p) (he:p.A=port p) (ht:Top p):¬Nonempty (Flight p.flipped):=by
  have hu:p.direction.A=0:=by
    rw [Shelf.step,Shelf.room,he,port,mul_div_cancel₀ _ h.k_pos.ne',sub_self,zero_div]
  have w:Focused p:=⟨Arch.rest h.rest h.angle,h.rest.positive⟩
  have he':=Shelf.red_rate (h.toSun.large h.angle) w
  have hj:=Shelf.rate_eq (h.toSun.large h.angle) w
  have hp:0<p.direction.e:=by
    have hz:=h.fair
    unfold Ascend.score at hz
    have ha:0<1+p.A:=add_pos zero_lt_one h.pos
    rw [hu] at he'
    field_simp at he'
    have he'':(1+p.A)^2*p.direction.e=(1+p.k+p.k*p.A)*p.β:=by
      unfold Params.k at *
      linear_combination -(1+p.A)*he'+hz
    exact pos_of_mul_pos_right (he''.trans_gt (mul_pos (by have:=h.k_pos;have:=h.pos;positivity) h.rest.away))
      (sq_nonneg _)
  have hs:Arch.squeeze p=0:=by simp [Arch.squeeze,h.fair]
  rw [Shelf.rate,h.grade,hu] at hj
  have hZ:Arch.boost p p.direction.e=0:=by
    simp only [Arch.boost,hs,V,hu,sub_zero,sub_self]
    change (0,0,(V p).2.2+p.A*p.direction.e)=(0,0,0)
    rw [show (V p).2.2+p.A*p.direction.e=0 by simp only [zero_div,sub_zero,mul_zero] at hj;linarith only [hj]]
  have hT:turned p (Arch.boost p p.direction.e)=0:=by simp [hZ,turned]
  rintro ⟨u⟩
  obtain ⟨l,r,hr,hL⟩:=Arch.push_rear (u:=u) h.rest h.angle hp.le (by rw [hs,zero_add];exact hp)
  simp only [hT,one_mul] at hL
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.upper_rem p.flipped 0 B
  have hc:ContinuousAt (fun x:ℝ=>r+x*M) 0:=by fun_prop
  obtain ⟨x,hx,hh⟩:=((show ∀ᶠx in 𝓝[<] (0:ℝ),x<0 from self_mem_nhdsWithin).and
    ((hc.eventually_mem (Ioi_mem_nhds (by simpa using hr : 0<r+0*M))).filter_mono nhdsWithin_le_nhds)).exists
  apply Arch.Arc.Loom.Wall.empty h.toGood h.angle ht
  apply l.roof (x:=x) (h.toSun.flip.large h.angle) rfl rfl
  intro y hy
  rw [l.press (d:=0) rfl rfl (by simp) hy]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_self,mul_zero,zero_mul,zero_add]
  linarith only [mul_neg_of_neg_of_pos hx hh,mul_neg_of_neg_of_pos hx (mul_pos hr hy),
    mul_le_mul_of_nonpos_left (hL _ hy) hx.le,mul_le_mul_of_nonneg_left (hM _ _ _ hy (hB _ hy).1 (hB _ hy).2) (sq_nonneg x)]
end Chambers.Ascend.Dune.Glade.Fir