import AscendDuneBraidActive261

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

structure Range (p:Params):Prop extends Sun p where
  power:0<res p 0 0
  high:p.q<1/3
  large:2<p.A
theorem south (h:Sun p):0<Bautin.Sky.dip p:=by
  have ha:=h.pos
  have hq:=h.left
  unfold Bautin.Sky.dip g;positivity
theorem bench (h:Range p):0<off p:=by
  have hv:0<p.A-1:=by linarith only [h.large]
  have hq:=h.left
  unfold off;positivity
theorem weak_power (h:Rest p):0<res p 0 0:=by
  have ha:=h.pos
  have hq:=h.left
  have he:res p 0 0=p.A*(p.β-p.C+p.q^2*p.t^2/(1+p.q)):=by
    unfold res
    rw [Stream.Rill.j_value h.toSun,p.interpolate_e h.pos h.bank.ne',h.pole,
      show Stream.Rill.H p=0 from h.flat]
    unfold off Bautin.Sky.dip g Params.t
    field_simp;ring
  have hp:=h.away
  have hh:=sub_pos.mpr (h.down.trans hp)
  exact he.trans_gt (by positivity)
def bonus (p:Params) (y:ℝ):=(off p*y+p.q*Bautin.Sky.dip p)/1000
theorem bank_low (h:Range p):0<u.firstValue:=by
  have hz:=h.power
  rw [Bautin.Sky.first_sign u 0,sub_zero] at hz
  exact pos_of_mul_pos_right hz (Bautin.Sky.first_weight u).le
theorem north (h:Range p):0<N u.b ∧ N u.b<1:=by
  have hv:2*p.k*N u.b<1:=(u.north.shape h.toSun.k_pos h.down).2.2.1
  have he:=u.rail_gap 0
  have hl:0<N u.b:=by
    by_contra! hn
    have ht:0≤(0-N u.b)*(1-p.k*(0+N u.b)):=mul_nonneg (sub_nonneg.mpr hn)
      (by linarith only [mul_nonpos_of_nonneg_of_nonpos h.toSun.k_pos.le hn])
    rw [←he] at ht
    unfold railA at ht;linarith only [ht,h.down]
  have hk:1<2*p.k:=by unfold Params.k;linarith only [h.high]
  exact ⟨hl,by linarith only [mul_lt_mul_of_pos_right hk hl,hv]⟩
theorem positive (h:Range p) (hy:0<y):0≤u.tangent y:=by
  by_contra! hn
  have he:=bank_low u h
  obtain ⟨l,hl,h₀⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 y from Ioo_mem_nhdsGT hy).and
    (u.tangent_low.eventually (Ioi_mem_nhds he))).exists
  obtain ⟨r,hr,h₁⟩:=((eventually_gt_atTop y).and (u.end_high.eventually (Ioi_mem_nhds (north u h).1))).exists
  obtain ⟨a,ha,h₂⟩:=u.fall_at hl.1 hl.2 h₀ hn
  obtain ⟨b,hb,h₃⟩:=u.rise_at hy hr hn h₁
  have h₄:0≤res p 0 0:=by rw [Bautin.Sky.first_sign u,sub_zero];exact (mul_pos (Bautin.Sky.first_weight u) he).le
  exact (Flight.quadratic_middle (hl.1.trans ha.1) (ha.2.trans hb.1)
    (u.angle_left (north u h).1) h₄ h₃).not_ge h₂

def R (y:ℝ):=u.tangent y*y+off p
def Q (y:ℝ):=run p (u.tangent y) y
def D (y:ℝ):=u.tangent y+u.ratioTerm y
def F (p:Params) (s y:ℝ):=p.C*y^2+(p.e+s)*y+(p.q*s^2+(1-p.A)*s+p.j-Bautin.Sky.dip p)
   - Bautin.Sky.dip p*(1+2*p.q)*(s-off p)/y
theorem R_D (hy:0<y):HasDerivAt (R u) (D u y) y:=by
  apply (((u.tangent_rate hy).fun_mul (hasDerivAt_id' y)).add_const _).congr_deriv
  unfold D;field_simp;ring
theorem Q_eq (h:Sun p) (y:ℝ):Q u y=p.q*Bautin.Sky.dip p+y*R u y:=by
  have hq:=h.left
  unfold Q run R Bautin.Sky.dip;field_simp;ring
theorem speed (h:Sun p) (hy:0<y):Q u y*D u y=F p (R u y) y:=by
  have hq:=h.left
  have he:=u.run_pos hy
  unfold D Q Flight.ratioTerm
  rw [mul_add,mul_div_cancel₀ _ he.ne']
  unfold F R res run Bautin.Sky.dip off g Params.k
  field_simp;ring

end Mesa

end Chambers.Ascend.Dune
