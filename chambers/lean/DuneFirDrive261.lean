import DuneFirStill261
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

def gapD (p:Params) (a:ℝ):=p.q*a-p.k
def B (p:Params) (a:ℝ):= -p.k*p.θ*(1+a)^2/gapD p a
def rail (p:Params) (a:ℝ):=point p a (B p a)
def kick (p:Params) (a:ℝ):= -p.k*p.θ*((1+2*p.q)*(1+a)-5)/(gapD p a)^2
theorem High.self (h:High p):rail p p.A=p:=by
  have he:=h.fair
  unfold Ascend.score at he
  have hv:B p p.A=p.β:=by
    apply (div_eq_iff (sub_pos.mpr h.tail).ne').mpr
    linarith only [he]
  rw [rail,hv,Arch.self h.rest]
theorem above (h:Sun p) (ha:0<gapD p a):0<a:=by
  exact pos_of_mul_pos_right (h.k_pos.trans (sub_pos.mp ha)) h.left.le
theorem positive (h:Sun p) (ht:p.θ<0) (ha:0<gapD p a):0<B p a:=by
  have he:=above h ha
  have hz:=mul_pos_of_neg_of_neg (neg_neg_of_pos h.k_pos) ht
  unfold B;positivity
theorem place (h:Sun p) (ht:p.θ<0) (ha:0<gapD p a) (hg:Good (rail p a))
    (hs:5<(1+2*p.q)*(1+a)):High (rail p a):=by
  have he:=Arch.zeros (b:=B p a) h (above h ha)
  have hv:Ascend.score (rail p a)=0:=by
    unfold Ascend.score rail;rw [he.2]
    change gapD p a*B p a+p.k*(1+a)^2*p.θ=0
    rw [B,mul_div_cancel₀ _ ha.ne'];ring
  exact ⟨⟨hg,ht,he.1,hv,hs.le⟩,hs⟩
theorem rail_cont {A:ℝ→ℝ} (ha:ContinuousAt A t) (hd:0<gapD p (A t)):
    ContinuousAt (fun x=>codeP (rail p (A x))) t:=by
  have hv:ContinuousAt (fun x=>gapD p (A x)) t:=by unfold gapD;fun_prop
  simp only [rail,Arch.recorded,chart,B];fun_prop (disch:=positivity)

theorem driving {A:ℝ→ℝ} (h:Sun p) (hs:0<s) (hc:ContDiffAt ℝ 1 A t)
    (ha:0<gapD p (A t)) (hr:Shelf.room p (A t)≠0)
    (hd:HasDerivAt A (s*(Shelf.room p (A t)/(1+A t))) t):
    Course.Track (fun x=>rail p (A x)) (Arch.boost (rail p (A t)) (kick p (A t))) s t:=by
  have he:=above h ha
  have hb:HasDerivAt (fun x=>B p (A x)) (s*(p.k*(p.θ-B p (A t))/A t+kick p (A t))) t:=by
    apply ((((hd.const_add 1).pow 2).const_mul (-p.k*p.θ)).fun_div
      ((hd.const_mul p.q).sub_const p.k) ha.ne').congr_deriv
    simp only [Pi.pow_apply,B,kick]
    change (_*gapD p (A t)-_*_)/(gapD p (A t))^2=_
    field_simp
    unfold gapD
    unfold Shelf.room Params.k
    ring
  exact (Arch.boosted (speed:=fun _=>s) (v:=fun x=>kick p (A x)) h he hs hr hc
    contDiffAt_const hd hb).track
theorem moving {A:ℝ→ℝ} (h:Sun p) (hc:ContDiffAt ℝ 1 A t)
    (hd:HasDerivAt A s t) (hs:0<s*Shelf.room p (A t)) (hw:High (rail p (A t))):
    Prior (fun x=>rail p (A x)) t:=by
  have ha:0<gapD p (A t):=sub_pos.mpr hw.tail
  have he:=above h ha
  have hr:=right_ne_zero_of_mul hs.ne'
  have ht:p.θ<0:=hw.angle
  let d:=kick p (A t)
  have hv:0<d:=div_pos (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos h.k_pos) ht)
    (sub_pos.mpr hw.large)) (sq_pos_of_pos ha)
  let b:=s/Shelf.room p (A t)*(1+A t)
  have hb:0<b:=mul_pos (div_pos_iff.mpr (mul_pos_iff.mp hs)) (by positivity)
  have hh:=driving h hb hc ha hr (hd.congr_deriv (by unfold b;field_simp))
  rintro _ hx ⟨u⟩
  have hf:Arch.squeeze (rail p (A t))=0:=by simp [Arch.squeeze,hw.fair]
  obtain ⟨l,r,hp,hl⟩:=Arch.push_rear (u:=u) hw.rest ht hv.le (by rw [hf,zero_add];exact hv)
  have hu:=hh.flipped hw.pos
  obtain ⟨x,⟨hg,hT⟩,hy⟩:=(hx.and (l.trend hu (.inl rfl) hp hl)).exists
  exact Arch.Arc.Loom.Wall.empty hg ht hT (l.roof (hg.toSun.flip.large ht) (hu.q x) (hu.C x)
    (fun y hz=>by simpa only [one_mul] using hy y hz))
end Chambers.Ascend.Dune.Glade.Fir