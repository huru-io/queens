import Queens.Bounds.Edge176.Bound
import Queens.Bounds.Signal175.Combined

namespace Queens.Signal175
open Finset Links168 Audit168 Torus21 Mask173 Fourier171.Fifth
noncomputable section

theorem lines : Edge176.Lines cap beta := by
  intro N q _ rough _ density size D sub card h inv a f zero
  have eq (c : Kind) : #((D c).image (castTo N)) = q :=
    (card_image_of_injOn ((castInj N).mono (sub c))).trans (card c)
  have dense (c : Kind) : 1111*N ≤ 10000*#((D c).image (castTo N)) := by
    rw [eq]; exact density
  have small (c : Kind) : 2*#((D c).image (castTo N)) ≤ N := by rw [eq]; omega
  rw [show (1-cap)/2 = Fourier171.Fifth.weight by norm_num [Fourier171.Fifth.weight,cap]]
  apply endpoint rough _ (dense a) f zero _ (Edge176.payment_even cap D h a)
  exact fun _ r P _ => ⟨four rough _ (dense a) (small a) r P,
    payments rough D dense small h inv a r P⟩

theorem bound : Board171.MaskBound beta :=
  Edge176.maskBound cap beta (by norm_num [cap]) (by norm_num [cap]) lines

#print axioms lines
#print axioms bound
end
end Queens.Signal175
