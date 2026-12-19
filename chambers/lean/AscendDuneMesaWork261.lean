import AscendDuneMesaSize261
import AscendDuneMesaMono261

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


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip

def pivot (p:Params) (l:ℝ):=2*p.q*l/(1-2*p.q)
def weight (p:Params) (l y:ℝ):=(1-2*p.q)*y-2*p.q*l
def work (l y:ℝ):=weight p l y*R u y+y*(y+l)*D u y+l*(p.A-1-y)
  +l*(1+2*p.q)*δ₀ p/y-2*p.q^2*δ₀ p - bonus p y

theorem choose (h:Range p):∃l>0,l*R u (pivot p l)=p.q^2*δ₀ p/2:=by
  have hq:=h.left
  have ha:=south h.toSun
  have hr:=bench h
  have hw:0<1-2*p.q:=by linarith only [h.high]
  let k:=p.q^2*δ₀ p/2
  have hk:0<k:=by unfold k;positivity
  let f:=fun y:ℝ=>(1-2*p.q)*y*R u y/(2*p.q)
  have hv:Tendsto f (𝓝[>] 0) (𝓝 0):=by
    have hx:Tendsto (fun y:ℝ=>y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
    unfold f;simpa only [mul_zero,zero_mul,zero_div] using ((hx.const_mul (1-2*p.q)).mul (low u)).div_const (2*p.q)
  obtain ⟨a,ha,he⟩:=(eventually_mem_nhdsWithin.and (hv.eventually (Iio_mem_nhds hk))).exists
  change 0<a at ha
  let b:=a+2*p.q*k/((1-2*p.q)*off p)
  have hb:a<b:=lt_add_of_pos_right _ (by positivity)
  have hi:k<f b:=by
    unfold f
    apply (lt_div_iff₀ (by positivity)).mpr
    have hB:=mul_le_mul_of_nonneg_left (base u h (ha.trans hb)) (mul_pos hw (ha.trans hb)).le
    have hA:2*p.q*k<(1-2*p.q)*b*off p:=by
      unfold b
      linarith only [div_mul_cancel₀ (2*p.q*k) (mul_pos hw hr).ne',mul_pos (mul_pos ha hr) hw]
    linarith only [hA,hB]
  have hC:ContinuousOn f (Icc a b):=by
    intro t ht;have h₁:=(R_D u (ha.trans_le ht.1)).continuousAt
    exact (((continuousAt_const.mul continuousAt_id).mul h₁).div_const _).continuousWithinAt
  obtain ⟨y,hy,h₁⟩:=intermediate_value_Icc hb.le hC ⟨he.le,hi.le⟩
  have hY:=ha.trans_le hy.1
  let l:=(1-2*p.q)*y/(2*p.q)
  have hl:0<l:=by unfold l;positivity
  refine ⟨l,hl,?_⟩
  rw [show pivot p l=y by unfold pivot l;field_simp]
  exact (show l*R u y=f y by unfold l f;ring).trans h₁
theorem positive_work (h:Range p):∃l>0,∃e>0,∀y:ℝ,0<y→e/y≤work u l y:=by
  obtain ⟨l,hl,he⟩:=choose u h
  have hq:=h.left
  have ha:=south h.toSun
  have hw:0<1-2*p.q:=by linarith only [h.high]
  let s:=pivot p l
  have hs:0<s:=by unfold s pivot;positivity
  let r:=R u s
  have hr:0<r:=(bench h).trans_le (base u h hs)
  have hA:δ₀ p≤(5/2)*r^2:=(size h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (bench h).le (base u h hs) _) (by norm_num))
  have h₀:=product p.q (δ₀ p) r l hq h.high ha hr hl hA he
  have hP:0<l*(1+2*p.q)*δ₀ p:=by positivity
  obtain ⟨e,hE,hc⟩:=margin hP (a:=(1-2*p.q)*r-l-r/1000) (b:=2*p.q*l*r+2*p.q^2*δ₀ p+p.q*δ₀ p/1000) (by linarith only [h₀])
  refine ⟨l,hl,e,hE,fun y hy=>(hc _ hy).trans ?_⟩
  have hb:weight p l y*r≤weight p l y*R u y:=by
    rcases lt_trichotomy y s with he|rfl|he
    · exact mul_le_mul_of_nonpos_left (mono u h hy he)
        (by unfold weight;linarith only [(lt_div_iff₀ hw).mp he])
    ·exact le_rfl
    exact mul_le_mul_of_nonneg_left (mono u h hs he)
      (by unfold weight;linarith only [(div_lt_iff₀ hw).mp he])
  unfold work weight bonus;unfold weight at hb
  linarith only [hb,mul_le_mul_of_nonneg_right (show off p≤r from base u h hs) hy.le,mul_nonneg (show 0≤y*(y+l) by positivity) (rate_nonneg u h hy),
    mul_pos hl (show 0<p.A-1 by linarith only [h.large])]

end Mesa

end Chambers.Ascend.Dune
