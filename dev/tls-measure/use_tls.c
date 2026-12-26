/* What the compiler would write into the object of a program that can reach
   net.secure: the one reference that keeps TLS in the executable. */
extern void sw_use_tls(void);
__attribute__((constructor)) static void use(void) { sw_use_tls(); }
