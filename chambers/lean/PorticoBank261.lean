import PorticoFrost261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model score)
variable {z:Data} {e:ℝ} {d:Coeff}
def eye:Coeff:=![0,1,0,0,0,0,0,0,1,0,0,0]
def shunt (z:Data) (e:ℝ):=Data.delta z-e • eye
def glide (z:Data) (g:Coeff) (e t:ℝ):=g+t • shunt z e
lemma shunt_zero:shunt z 0=Data.delta z:=by simp [shunt]
lemma glide_zero:glide z g e 0=g:=by simp [glide]
lemma glide_plain:glide z (model u) 0 t=model (Data.slide u z t):=by
  rw [glide,shunt_zero]
  funext i;fin_cases i <;>simp [model,Data.delta,Data.slide,Data.a,Data.b,Data.c,Data.d] <;>ring
lemma moved:score (Data.slide u z t)=score u+t*score z:=by simp [score,Data.slide,Data.a,Data.c];ring
lemma lining (e t:ℝ):HasDerivAt (glide z g e) (shunt z e) t:=by
  have hh:=((hasDerivAt_id' t).smul_const (shunt z e)).const_add g
  rw [one_smul] at hh;exact hh
lemma ruddy (h:Ruddy g) (he:0≤e) (ht:0≤t):Ruddy (glide z g e t):=by
  have ha:vel (glide z g e t) 0=vel g 0:=by ext <;>simp [vel,hom,glide,shunt,Data.delta,eye]
  have hb:tr (glide z g e t) 0=tr g 0-2*t*e:=by simp [glide,shunt,Data.delta,eye,tr];ring
  exact ⟨ha.trans h.1,hb.trans_lt (by linarith only [h.2,mul_nonneg ht he])⟩
lemma skim (h:Quill u) (hz:score z<0) (H:Signed (field (model u)) 0):
    ∀ᶠ t in 𝓝 (0:ℝ),
      rest H 1 (glide z (model u) 0 t,0)=t*(Hopf.pref (mark (model u)) 2*score z/8) ∧
      ∀x,front H (glide z (model u) 0 t,x)=x^2*rest H 1 (glide z (model u) 0 t,x):=by
  let G:=fun t=>mark (model (Data.slide u z t))
  have he:G 0=(model u,0):=by simp [G,mark,Data.slide]
  have hc:Continuous G:=(Data.continuous.comp Data.cont_slide).prodMk continuous_const
  have ht:Tendsto G (𝓝 0) (𝓝 (model u,0)):=he ▸ hc.tendsto 0
  filter_upwards [ht.eventually (Hopf.jet_form H)] with t ht
  have hi: (∀i<2,Hopf.jet H (G t) i=0) ∧ Hopf.jet H (G t) 2=t*(Hopf.pref (mark (model u)) 2*score z/8):=by
    rcases eq_or_ne t 0 with rfl|hn
    · have ha:=((jets H).self_of_nhds h).1
      rw [he,zero_mul];exact ⟨fun _ hi=>ha _ (by omega),ha 2 (by decide)⟩
    have hh:8*D4 (Data.quad (Data.slide u z t))=t*score z:=by
      change Hopf.first (model (Data.slide u z t)) 0=_
      rw [Data.first,moved,h.1.flat,zero_add]
    have hq:=right_ne_zero_of_mul (hh.trans_ne (mul_ne_zero hn hz.ne))
    have hx:=ht _ _ _ (FourCycles.Focus.General.F4 _) hq Data.zero (weak _)
    refine ⟨fun i hi=>by rw [hx i hi.le,zero_pow (by omega),zero_mul],?_⟩
    have hw:=hx 2 le_rfl
    change Hopf.jet H (G t) 2=0^0*(Hopf.pref (mark (model (Data.slide u z t))) 2*D4 (Data.quad (Data.slide u z t))) at hw
    rw [hw,boost_pref u]
    linear_combination Hopf.pref (mark (model u)) 2/8*hh
  rw [glide_plain];refine ⟨(rest_jet 1 _).trans hi.2,fun x=>?_⟩
  rcases eq_or_ne x 0 with rfl|hn
  · rw [zero_pow (by decide:2≠0),zero_mul];exact hi.1 0 (by decide)
  exact normalized 1 hi.1 hn
end Local
end Chambers.Portico
